import ASZProof.FrozenReduction
import ASZProof.RecolouringProbability

open SimpleGraph Set MeasureTheory
open scoped BigOperators

namespace ASZ

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

noncomputable def maskEdges {v : V} (p : G.Walk v v) (b : ℕ) : Finset (Sym2 V) := by
  classical
  exact (Finset.range p.length |>.filter (fun i => i % 2 = b)).image (cycleEdge p)

theorem mem_maskEdges {v : V} (p : G.Walk v v) (b : ℕ) (e : Sym2 V) :
    e ∈ maskEdges p b ↔ ∃ i < p.length, i % 2 = b ∧ cycleEdge p i = e := by
  classical
  simp only [maskEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨i, ⟨hit, hib⟩, he⟩ => ⟨i, hit, hib, he⟩,
    fun ⟨i, hit, hib, he⟩ => ⟨i, ⟨hit, hib⟩, he⟩⟩

omit [DecidableEq V] in
theorem cycleEdge_injOn {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Set.InjOn (cycleEdge p) {i | i < p.length} := by
  intro i hi j hj he
  have hi' : i < p.edges.length := p.length_edges.symm ▸ hi
  have hj' : j < p.edges.length := p.length_edges.symm ▸ hj
  have hh : p.edges[i] = p.edges[j] := by
    rw [Walk.getElem_edges hi', Walk.getElem_edges hj']
    exact he
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp.edges_nodup)
    (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hh)

theorem maskEdges_subset_cycle {v : V} (p : G.Walk v v) (b : ℕ) :
    maskEdges p b ⊆ p.edges.toFinset := by
  intro e he
  obtain ⟨i, hi, _, rfl⟩ := (mem_maskEdges p b e).mp he
  exact List.mem_toFinset.mpr (cycleEdge_mem p hi)

theorem maskEdges_eq_image_range {v : V} (p : G.Walk v v) (b : ℕ)
    (hb : b < 2) (heven : p.length % 2 = 0) :
    maskEdges p b = (Finset.range (p.length / 2)).image (fun i => cycleEdge p (2 * i + b)) := by
  classical
  ext e
  rw [mem_maskEdges, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hib, hEdge⟩
    refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show 2 * (i / 2) + b = i by omega, hEdge]
  · rintro ⟨i, hi, hEdge⟩
    have hi' := Finset.mem_range.mp hi
    exact ⟨2 * i + b, by omega, by omega, hEdge⟩

theorem maskEdges_card {v : V} {p : G.Walk v v} (hp : p.IsCycle) (b : ℕ)
    (hb : b < 2) (heven : p.length % 2 = 0) :
    (maskEdges p b).card = p.length / 2 := by
  classical
  rw [maskEdges_eq_image_range p b hb heven, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro i hi j hj hh
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hindex := cycleEdge_injOn hp (show 2 * i + b < p.length by omega)
      (show 2 * j + b < p.length by omega) hh
    omega

theorem cycleEdges_card {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    p.edges.toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges]

def IncidentPair (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∃ (u v w : V), G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ S = {s(u, v), s(u, w)}

def OldCycle (c : Sym2 V → Fin k) (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ S = p.edges.toFinset ∧
    (p.edges.map c).toFinset.card ≤ 2

def HalfCycle (c : Sym2 V → Fin k) (S M : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ S = p.edges.toFinset ∧
    p.length % 2 = 0 ∧ ∃ (b : ℕ) (a : Fin k), b < 2 ∧ M = maskEdges p b ∧
      ∀ i < p.length, i % 2 ≠ b → c (cycleEdge p i) = a

abbrev BadEvent (G : SimpleGraph V) (c : Sym2 V → Fin k) :=
  {S : Finset (Sym2 V) // IncidentPair G S} ⊕
    ({S : Finset (Sym2 V) // OldCycle (G := G) c S} ⊕
     {SM : Finset (Sym2 V) × Finset (Sym2 V) // HalfCycle (G := G) c SM.1 SM.2})

noncomputable instance [Fintype V] (G : SimpleGraph V) (c : Sym2 V → Fin k) :
    Fintype (BadEvent G c) := Fintype.ofFinite _

def BadEvent.support {c : Sym2 V → Fin k} : BadEvent G c → Finset (Sym2 V)
  | .inl e => e.val
  | .inr (.inl e) => e.val
  | .inr (.inr e) => e.val.1

def BadEvent.kind {c : Sym2 V → Fin k} : BadEvent G c → AcyclicRecolouring.Kind
  | .inl _ => .pair
  | .inr (.inl _) => .surviving
  | .inr (.inr e) => .alternating (e.val.1.card / 2 - 10)

def BadEvent.local {c : Sym2 V → Fin k}
    (i : BadEvent G c) : Set (i.support → Bool) :=
  match i with
  | .inl _ => {f | ∀ e, f e = true}
  | .inr (.inl _) => {f | ∀ e, f e = false}
  | .inr (.inr e) => {f | ∀ a, f a = decide ((a : Sym2 V) ∈ e.val.2)}

theorem matching_and_avoids_of_catalogue {c : Sym2 V → Fin k} {select : Sym2 V → Bool}
    (hs : ∀ i : BadEvent G c, (fun e : i.support => select e) ∉ i.local) :
    Matching G select ∧
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TypeII c select p) ∧
      (∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TypeIII c select p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w huv huw hvw hsel
    let i : BadEvent G c := .inl ⟨{s(u, v), s(u, w)}, u, v, w, huv, huw, hvw, rfl⟩
    apply hs i
    intro e
    have he : e.val = s(u, v) ∨ e.val = s(u, w) := by
      simpa only [i, BadEvent.support, Finset.mem_insert, Finset.mem_singleton] using e.property
    rcases he with he | he
    · change select e.val = true
      exact he.symm ▸ hsel.1
    · change select e.val = true
      exact he.symm ▸ hsel.2
  · intro v p hp h
    let i : BadEvent G c := .inr (.inl ⟨p.edges.toFinset, v, p, hp, rfl, h.1⟩)
    apply hs i
    intro e
    exact h.2 e.val (List.mem_toFinset.mp e.property)
  · intro v p hp h
    obtain ⟨heven, a, b, hb, hmask⟩ := h
    let i : BadEvent G c := .inr (.inr
      ⟨(p.edges.toFinset, maskEdges p (1 - b)), v, p, hp, rfl, heven, 1 - b, a,
        by omega, rfl, by
          intro j hj hj'
          have hjb : j % 2 = b := by omega
          have hh := hmask j hj
          rw [ite_eq_left hjb] at hh
          exact hh.2⟩)
    apply hs i
    intro e
    change select e.val = decide (e.val ∈ maskEdges p (1 - b))
    have he : e.val ∈ p.edges := List.mem_toFinset.mp e.property
    by_cases hm : e.val ∈ maskEdges p (1 - b)
    · obtain ⟨j, hj, heq, hje⟩ := (mem_maskEdges p (1 - b) e.val).mp hm
      have hjb : j % 2 ≠ b := by omega
      have hsel : select (cycleEdge p j) = true := by simpa [hjb] using (hmask j hj)
      rw [hje] at hsel
      simp [hm, hsel]
    · obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
      rw [Walk.getElem_edges hj] at hje
      have hj' : j < p.length := p.length_edges ▸ hj
      have hjb : j % 2 = b := by
        by_contra hneq
        exact hm ((mem_maskEdges p (1 - b) e.val).mpr ⟨j, hj', by omega, hje⟩)
      have hsel := hmask j hj'
      rw [ite_eq_left hjb] at hsel
      have hs0 := hsel.1
      change cycleEdge p j = e.val at hje
      rw [hje] at hs0
      simp [hm, hs0]

theorem IncidentPair.card_eq_two {S : Finset (Sym2 V)} (hS : IncidentPair G S) :
    S.card = 2 := by
  obtain ⟨u, v, w, huv, _, hvw, rfl⟩ := hS
  apply Finset.card_pair
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
  · exact hvw h
  · exact huv.ne h.symm

theorem HalfCycle.mask_subset {c : Sym2 V → Fin k} {S M : Finset (Sym2 V)}
    (h : HalfCycle (G := G) c S M) : M ⊆ S := by
  obtain ⟨v, p, hp, rfl, heven, b, a, hb, rfl, hold⟩ := h
  exact maskEdges_subset_cycle p b

theorem HalfCycle.card_mask {c : Sym2 V → Fin k} {S M : Finset (Sym2 V)}
    (h : HalfCycle (G := G) c S M) : M.card = S.card / 2 := by
  obtain ⟨v, p, hp, rfl, heven, b, a, hb, rfl, hold⟩ := h
  rw [cycleEdges_card hp]
  exact maskEdges_card hp b hb heven

theorem BadEvent.measurableLocal {c : Sym2 V → Fin k} (i : BadEvent G c) :
    MeasurableSet i.local := by
  classical
  cases i with
  | inl e =>
    change MeasurableSet {f : e.val → Bool | ∀ a, f a = true}
    rw [show {f : e.val → Bool | ∀ a, f a = true} =
      {fun _ => true} by ext f; simp [funext_iff]]
    exact MeasurableSet.singleton _
  | inr i =>
    cases i with
    | inl e =>
      change MeasurableSet {f : e.val → Bool | ∀ a, f a = false}
      rw [show {f : e.val → Bool | ∀ a, f a = false} =
        {fun _ => false} by ext f; simp [funext_iff]]
      exact MeasurableSet.singleton _
    | inr e =>
      change MeasurableSet {f : e.val.1 → Bool | ∀ a, f a = decide (a.val ∈ e.val.2)}
      rw [show {f : e.val.1 → Bool | ∀ a, f a = decide (a.val ∈ e.val.2)} =
        {fun a : e.val.1 => decide (a.val ∈ e.val.2)} by ext f; simp [funext_iff]]
      exact MeasurableSet.singleton _

theorem BadEvent.localMass {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {c : Sym2 V → Fin k}
    (hd : (2 : ℝ) ≤ G.maxDegree) (hg : HasGirthBound G 2000) (i : BadEvent G c) :
    (BernoulliRecolouring.measure (RecolouringProbability.markRate _ hd)).real
        ((fun (ω : Sym2 V → Bool) (e : i.support) => ω e) ⁻¹' i.local) ≤
      AcyclicRecolouring.eventWeight (G.maxDegree : ℝ) i.kind *
        Real.exp (-((i.support.card : ℝ) / (48 * (G.maxDegree : ℝ)))) := by
  classical
  cases i with
  | inl e =>
    have heq : ((fun (ω : Sym2 V → Bool) (x : e.val) => ω x) ⁻¹'
        {f | ∀ x, f x = true}) = {ω | ∀ x ∈ e.val, ω x = true} := by
      ext ω
      simp
    change (BernoulliRecolouring.measure _).real
      ((fun (ω : Sym2 V → Bool) (x : e.val) => ω x) ⁻¹' {f | ∀ x, f x = true}) ≤ _
    rw [heq]
    exact (RecolouringProbability.pairInequality hd e.val e.property.card_eq_two).le
  | inr i =>
    cases i with
    | inl e =>
      obtain ⟨v, p, hp, hE, _⟩ := e.property
      have h := hg v p hp
      rw [← cycleEdges_card hp, ← hE] at h
      have heq : ((fun (ω : Sym2 V → Bool) (x : e.val) => ω x) ⁻¹'
          {f | ∀ x, f x = false}) = {ω | ∀ x ∈ e.val, ω x = false} := by
        ext ω
        simp
      change (BernoulliRecolouring.measure _).real
        ((fun (ω : Sym2 V → Bool) (x : e.val) => ω x) ⁻¹' {f | ∀ x, f x = false}) ≤ _
      rw [heq]
      exact (RecolouringProbability.survivalInequality hd e.val h).le
    | inr e =>
      obtain ⟨⟨S, M⟩, hhalf⟩ := e
      have hsubset := hhalf.mask_subset
      have hmask := hhalf.card_mask
      have hE : S.card = 2 * (S.card / 2) := by
        obtain ⟨v, p, hp, rfl, heven, _⟩ := hhalf
        rw [cycleEdges_card hp]
        omega
      have hg' : 2000 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) ≤
          (S.card : ℝ) := by
        obtain ⟨v, p, hp, hS, _⟩ := hhalf
        change S = p.edges.toFinset at hS
        rw [hS, cycleEdges_card hp]
        exact hg v p hp
      have hk : 10 ≤ S.card / 2 := by
        apply AcyclicRecolouring.minimumAlternatingHalfLength hd
        rw [hE] at hg'
        exact_mod_cast hg'
      let a : Sym2 V → Bool := fun e => decide (e ∈ M)
      have hfilter : (S.filter fun e => a e = true) = M := by
        ext x
        simp only [Finset.mem_filter, a, decide_eq_true_eq]
        exact and_iff_right_of_imp fun h => hsubset h
      have hsize : (S.filter fun e => a e = true).card = S.card / 2 :=
        hfilter ▸ hmask
      have hmass := RecolouringProbability.alternateInequality hd S a a (S.card / 2)
        (by omega) hE hsize hsize
      rw [Set.union_self] at hmass
      have heq : 10 + (S.card / 2 - 10) = S.card / 2 := by omega
      change (BernoulliRecolouring.measure (RecolouringProbability.markRate _ hd)).real
          {ω : Sym2 V → Bool | ∀ (x : S), ω x = a x} ≤
        (1 / (2 * (G.maxDegree : ℝ)) ^ (10 + (S.card / 2 - 10))) *
          Real.exp (-((S.card : ℝ) / (48 * (G.maxDegree : ℝ))))
      have hpred :
          {ω : Sym2 V → Bool | ∀ (x : S), ω x = a x} = {ω | ∀ x ∈ S, ω x = a x} := by
        ext ω
        simp
      rw [heq, hpred]
      exact hmass.le

end ASZ
