import ASZProof.BadEventCatalogue
import ASZProof.RootedCycleMask

namespace ASZ

open SimpleGraph

/-- A simple cycle represented once by its undirected edge set. -/
def IsCycleEdgeSet {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edges.toFinset = S

private theorem both_colours_at_cycle_vertex {V K : Type} {G : SimpleGraph V}
    {c : Sym2 V → K} (hc : Proper G c) {v u : V} {p : G.Walk v v}
    (hp : p.IsCycle) (hu : u ∈ p.support) {a b : K}
    (hcol : ∀ e ∈ p.edges, c e = a ∨ c e = b) :
    (∃ w, s(u, w) ∈ p.edges ∧ c s(u, w) = a) ∧
    (∃ w, s(u, w) ∈ p.edges ∧ c s(u, w) = b) := by
  classical
  let q := p.rotate u hu
  have hq : q.IsCycle := hp.rotate hu
  have hfirst : s(u, q.snd) ∈ p.edges :=
    (p.rotate_edges u hu).perm.mem_iff.mp (q.mk_start_snd_mem_edges hq.not_nil)
  have hlast : s(u, q.penultimate) ∈ p.edges := by
    rw [Sym2.eq_swap]
    exact (p.rotate_edges u hu).perm.mem_iff.mp (q.mk_penultimate_end_mem_edges hq.not_nil)
  have hne := hc u q.snd q.penultimate
    ((mem_edgeSet (G := G)).mp (p.edges_subset_edgeSet hfirst))
    ((mem_edgeSet (G := G)).mp (p.edges_subset_edgeSet hlast)) hq.snd_ne_penultimate
  rcases hcol _ hfirst with hfa | hfb
  · have hlb := (hcol _ hlast).resolve_left fun hla => hne (hfa.trans hla.symm)
    exact ⟨⟨_, hfirst, hfa⟩, ⟨_, hlast, hlb⟩⟩
  · have hla := (hcol _ hlast).resolve_right fun hlb => hne (hfb.trans hlb.symm)
    exact ⟨⟨_, hlast, hla⟩, ⟨_, hfirst, hfb⟩⟩

private theorem walk_edges_subset_coloured_cycle {V K : Type} {G : SimpleGraph V}
    {c : Sym2 V → K} (hc : Proper G c) {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) {a b : K} (hpcol : ∀ e ∈ p.edges, c e = a ∨ c e = b)
    {x y : V} (q : G.Walk x y) (hx : x ∈ p.support)
    (hqcol : ∀ e ∈ q.edges, c e = a ∨ c e = b) :
    ∀ e ∈ q.edges, e ∈ p.edges := by
  induction q with
  | nil => simp
  | @cons u w _ huw tail ih =>
    have hw : s(u, w) ∈ p.edges := by
      obtain ⟨ha, hb⟩ := both_colours_at_cycle_vertex hc hp hx hpcol
      rcases hqcol s(u, w) (by simp) with hwa | hwb
      · obtain ⟨z, hz, hza⟩ := ha
        have heq : w = z := by
          by_contra hne
          exact hc u w z huw ((mem_edgeSet (G := G)).mp (p.edges_subset_edgeSet hz))
            hne (hwa.trans hza.symm)
        simpa [heq] using hz
      · obtain ⟨z, hz, hzb⟩ := hb
        have heq : w = z := by
          by_contra hne
          exact hc u w z huw ((mem_edgeSet (G := G)).mp (p.edges_subset_edgeSet hz))
            hne (hwb.trans hzb.symm)
        simpa [heq] using hz
    have hrest := ih (p.snd_mem_support_of_mem_edges hw)
      (fun e he => hqcol e (by simp [he]))
    intro e he
    rcases (List.mem_cons.mp he) with rfl | he
    · exact hw
    · exact hrest e he

/-- Within two colours, any two simple cycles that share one vertex have identical edges. -/
theorem twoColourCycles_edges_eq_of_common_vertex {V K : Type} {G : SimpleGraph V}
    [DecidableEq V] {c : Sym2 V → K} (hc : Proper G c) {v w u : V}
    {p : G.Walk v v} {q : G.Walk w w} (hp : p.IsCycle) (hq : q.IsCycle)
    (hup : u ∈ p.support) (huq : u ∈ q.support) {a b : K}
    (hpcol : ∀ e ∈ p.edges, c e = a ∨ c e = b)
    (hqcol : ∀ e ∈ q.edges, c e = a ∨ c e = b) :
    p.edges.toFinset = q.edges.toFinset := by
  let p' := p.rotate u hup
  let q' := q.rotate u huq
  have hP (e : Sym2 V) : e ∈ p'.edges ↔ e ∈ p.edges := (p.rotate_edges u hup).perm.mem_iff
  have hQ (e : Sym2 V) : e ∈ q'.edges ↔ e ∈ q.edges := (q.rotate_edges u huq).perm.mem_iff
  ext e
  simp only [List.mem_toFinset]
  constructor
  · intro he
    exact walk_edges_subset_coloured_cycle hc hq hqcol p' huq
      (fun f hm => hpcol _ ((hP f).mp hm)) e ((hP e).mpr he)
  · intro he
    exact walk_edges_subset_coloured_cycle hc hp hpcol q' hup
      (fun f hm => hqcol _ ((hQ f).mp hm)) e ((hQ e).mpr he)

/-- The uniqueness step of Alon–Sudakov–Zaks, Lemma 7(2), counted by edge sets. -/
theorem twoColourCycleEdgeSet_unique {V K : Type} {G : SimpleGraph V}
    [DecidableEq V] {c : Sym2 V → K} (hc : Proper G c) {e : Sym2 V} {b : K}
    {S T : Finset (Sym2 V)} (hS : IsCycleEdgeSet G S) (hT : IsCycleEdgeSet G T)
    (heS : e ∈ S) (heT : e ∈ T)
    (hScol : ∀ f ∈ S, c f = c e ∨ c f = b)
    (hTcol : ∀ f ∈ T, c f = c e ∨ c f = b) : S = T := by
  obtain ⟨v, p, hp, rfl⟩ := hS
  obtain ⟨w, q, hq, rfl⟩ := hT
  induction e using Sym2.ind with
  | h u z =>
    exact twoColourCycles_edges_eq_of_common_vertex hc hp hq
      (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp heS))
      (q.fst_mem_support_of_mem_edges (List.mem_toFinset.mp heT))
      (fun f hf => hScol f (List.mem_toFinset.mpr hf))
      (fun f hf => hTcol f (List.mem_toFinset.mpr hf))

/-- One slot for each colour different from the colour of the specified edge. -/
theorem bichromaticCycleEdgeSets_card_le {V K : Type} [DecidableEq V]
    [Fintype K] [DecidableEq K] {G : SimpleGraph V} {c : Sym2 V → K}
    (hc : Proper G c) (e : Sym2 V) (F : Finset (Finset (Sym2 V)))
    (hF : ∀ S ∈ F, IsCycleEdgeSet G S ∧ e ∈ S ∧
      ∃ b : K, b ≠ c e ∧ ∀ f ∈ S, c f = c e ∨ c f = b) :
    F.card ≤ Fintype.card K - 1 := by
  classical
  have hChoice (S : F) : ∃ b : K, b ≠ c e ∧ ∀ f ∈ S.val, c f = c e ∨ c f = b :=
    (hF S.val S.property).2.2
  choose b hbne hbcol using hChoice
  let dest : F → {x : K // x ≠ c e} := fun S => ⟨b S, hbne S⟩
  have hInj : Function.Injective dest := by
    intro S T heq
    have hb : b T = b S := congrArg (fun x : {x : K // x ≠ c e} => x.val) heq.symm
    apply Subtype.ext
    exact twoColourCycleEdgeSet_unique hc (hF S.val S.property).1 (hF T.val T.property).1
      (hF S.val S.property).2.1 (hF T.val T.property).2.1 (hbcol S)
      (fun f hf => by simpa only [hb] using hbcol T f hf)
  have hCard := Fintype.card_le_of_injective dest hInj
  have hDest : Fintype.card {x : K // x ≠ c e} = Fintype.card K - 1 := by
    have hFilter := Fintype.card_of_subtype (Finset.univ.erase (c e))
      (fun x => by simp : ∀ x : K, x ∈ Finset.univ.erase (c e) ↔ x ≠ c e)
    rw [hFilter, Finset.card_erase_of_mem (Finset.mem_univ (c e)), Finset.card_univ]
  rwa [Fintype.card_coe, hDest] at hCard

/-- Free neighbour choices in an oriented half-monochromatic cycle. The parity names
the half to recolour. When it is even, the first choice identifies the retained colour. -/
def halfCycleChoiceEdge (parity j : ℕ) : ℕ :=
  if parity = 1 then 2 * j + 1 else if j = 0 then 1 else 2 * j

noncomputable def halfCycleCode {V : Type} {G : SimpleGraph V} {u : V} {d k : ℕ}
    (rank : ∀ x : V, {y : V // G.Adj x y} ↪ Fin d) (parity : ℕ)
    (p : G.Walk u u) (hp : p.length = 2 * k) (j : Fin (k - 1)) : Fin d :=
  let i := halfCycleChoiceEdge parity j
  rank (p.getVert i)
    ⟨p.getVert (i + 1), p.adj_getVert_succ (i := i) (by
      have hj := j.isLt
      dsimp [i, halfCycleChoiceEdge]
      by_cases h : parity = 1
      · rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        split <;> omega)⟩

private theorem eq_next_of_code {V : Type} {G : SimpleGraph V} {u : V} {d k parity : ℕ}
    {rank : ∀ x : V, {y : V // G.Adj x y} ↪ Fin d}
    {p q : G.Walk u u} {hp : p.length = 2 * k} {hq : q.length = 2 * k}
    (hcode : halfCycleCode rank parity p hp = halfCycleCode rank parity q hq)
    (j : Fin (k - 1))
    (hhere : p.getVert (halfCycleChoiceEdge parity j) = q.getVert (halfCycleChoiceEdge parity j)) :
    p.getVert (halfCycleChoiceEdge parity j + 1) = q.getVert (halfCycleChoiceEdge parity j + 1) := by
  have hRank {x y : V} (s : {z : V // G.Adj x z}) (t : {z : V // G.Adj y z})
      (hxy : x = y) (h : rank x s = rank y t) : s.val = t.val := by
    subst y
    exact congrArg Subtype.val ((rank x).injective h)
  exact hRank _ _ hhere (congrFun hcode j)

private theorem eq_next_of_colour {V K : Type} {G : SimpleGraph V} {u : V}
    {c : Sym2 V → K} (hc : Proper G c) {p q : G.Walk u u} {i : ℕ}
    (hp : i < p.length) (hq : i < q.length)
    (hhere : p.getVert i = q.getVert i)
    (hcolour : c (cycleEdge p i) = c (cycleEdge q i)) :
    p.getVert (i + 1) = q.getVert (i + 1) := by
  by_contra hdiff
  have hp' := p.adj_getVert_succ hp
  have hq' := q.adj_getVert_succ hq
  unfold cycleEdge at hcolour
  rw [← hhere] at hcolour hq'
  exact hc _ _ _ hp' hq' hdiff hcolour

/-- The initial oriented edge, parity, and encoded free choices determine the whole walk. -/
theorem halfCycleCode_injective {V K : Type} {G : SimpleGraph V} {u : V} {d k parity : ℕ}
    {c : Sym2 V → K} (hc : Proper G c) (hk : 2 ≤ k) (hparity : parity < 2)
    {rank : ∀ x : V, {y : V // G.Adj x y} ↪ Fin d}
    {p q : G.Walk u u} (hp : p.length = 2 * k) (hq : q.length = 2 * k)
    (hstart : p.getVert 1 = q.getVert 1) {a b : K}
    (hP : ∀ i < p.length, i % 2 ≠ parity → c (cycleEdge p i) = a)
    (hQ : ∀ i < q.length, i % 2 ≠ parity → c (cycleEdge q i) = b)
    (hcode : halfCycleCode rank parity p hp = halfCycleCode rank parity q hq) : p = q := by
  have hfirst : p.getVert 0 = q.getVert 0 := by simp
  have hclosed : p.getVert (2 * k) = q.getVert (2 * k) := by
    have h₁ : p.getVert (2 * k) = u := by simpa only [hp] using p.getVert_length
    have h₂ : q.getVert (2 * k) = u := by simpa only [hq] using q.getVert_length
    exact h₁.trans h₂.symm
  have hSecond : parity = 0 → p.getVert 2 = q.getVert 2 := by
    intro hb
    have h := eq_next_of_code hcode (⟨0, by omega⟩ : Fin (k - 1))
    simpa [halfCycleChoiceEdge, hb] using h (by simpa [halfCycleChoiceEdge, hb] using hstart)
  have hab : a = b := by
    by_cases hb : parity = 0
    · rw [← hP 1 (by omega) (by omega), ← hQ 1 (by omega) (by omega)]
      unfold cycleEdge
      rw [hstart, hSecond hb]
    · rw [← hP 0 (by omega) (by omega), ← hQ 0 (by omega) (by omega)]
      unfold cycleEdge
      rw [hfirst, hstart]
  have hfar : parity = 0 → p.getVert (2 * k - 1) = q.getVert (2 * k - 1) := by
    intro hb
    let j := 2 * k - 1
    have hj : j + 1 = 2 * k := by dsimp [j]; omega
    have hjp := p.adj_getVert_succ (i := j) (by dsimp [j]; omega)
    have hjq := q.adj_getVert_succ (i := j) (by dsimp [j]; omega)
    have hcolour := (hP j (by dsimp [j]; omega) (by dsimp [j]; omega)).trans
      (hab.trans (hQ j (by dsimp [j]; omega) (by dsimp [j]; omega)).symm)
    have hpu : p.getVert (j + 1) = u := by rw [hj, ← hp, p.getVert_length]
    have hqu : q.getVert (j + 1) = u := by rw [hj, ← hq, q.getVert_length]
    rw [hpu] at hjp
    rw [hqu] at hjq
    unfold cycleEdge at hcolour
    rw [hpu, hqu, Sym2.eq_swap (a := p.getVert j), Sym2.eq_swap (a := q.getVert j)] at hcolour
    by_contra hne
    exact hc u _ _ hjp.symm hjq.symm hne hcolour
  apply Walk.ext_getVert_le_length (hp.trans hq.symm)
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hzero : m = 0
    · simpa only [hzero] using hfirst
    by_cases hone : m = 1
    · simpa only [hone] using hstart
    by_cases hend : m = 2 * k
    · simpa only [hend] using hclosed
    let i := m - 1
    have hi : i + 1 = m := by dsimp [i]; omega
    have hip : i < p.length := by dsimp [i]; omega
    have hiq : i < q.length := by dsimp [i]; omega
    have hhere : p.getVert i = q.getVert i := ih i (by dsimp [i]; omega) hip.le
    by_cases hsel : i % 2 = parity
    · by_cases hphase : parity = 1
      · let j : Fin (k - 1) := ⟨i / 2, by omega⟩
        have hj : halfCycleChoiceEdge parity j = i := by
          change halfCycleChoiceEdge parity (i / 2) = i
          simp only [halfCycleChoiceEdge, hphase, ite_true]
          omega
        rw [← hi]
        exact hj ▸ eq_next_of_code hcode j (hj.symm ▸ hhere)
      · have hb : parity = 0 := by omega
        by_cases hlast : m = 2 * k - 1
        · simpa only [hlast] using hfar hb
        let j : Fin (k - 1) := ⟨i / 2, by omega⟩
        have hj : halfCycleChoiceEdge parity j = i := by
          change halfCycleChoiceEdge parity (i / 2) = i
          have hpos : i / 2 ≠ 0 := by omega
          simp only [halfCycleChoiceEdge, hphase, hpos, ite_false]
          omega
        rw [← hi]
        exact hj ▸ eq_next_of_code hcode j (hj.symm ▸ hhere)
    · rw [← hi]
      exact eq_next_of_colour hc hip hiq hhere
        ((hP i hip hsel).trans (hab.trans (hQ i hiq hsel).symm))

/-- Lemma 7(3) for a family whose members have been oriented at the specified edge.
The event index retains both the full edge set and the alternating mask. -/
theorem orientedHalfCycleEvents_card_le {V K : Type} [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → K} (hc : Proper G c) {u v : V} {d k : ℕ} (hk : 2 ≤ k)
    (rank : ∀ x : V, {y : V // G.Adj x y} ↪ Fin d)
    (mask : G.Walk u u → ℕ → Finset (Sym2 V))
    (F : Finset (Finset (Sym2 V) × Finset (Sym2 V)))
    (hF : ∀ E ∈ F, ∃ (p : G.Walk u u) (parity : ℕ) (a : K),
      p.length = 2 * k ∧ p.getVert 1 = v ∧ parity < 2 ∧
      (∀ i < p.length, i % 2 ≠ parity → c (cycleEdge p i) = a) ∧
      E = (p.edges.toFinset, mask p parity)) :
    F.card ≤ 2 * d ^ (k - 1) := by
  classical
  have hw (E : F) := hF E.val E.property
  choose p parity a hp hv hpar hcol hEq using hw
  let encode : F → Fin 2 × (Fin (k - 1) → Fin d) := fun E =>
    (⟨parity E, hpar E⟩, halfCycleCode rank (parity E) (p E) (hp E))
  have hinj : Function.Injective encode := by
    intro E D heq
    have hparity : parity E = parity D := congrArg (fun x => x.1.val) heq
    have hcode : halfCycleCode rank (parity E) (p E) (hp E) =
        halfCycleCode rank (parity E) (p D) (hp D) := by
      have h := congrArg Prod.snd heq
      change halfCycleCode rank (parity E) (p E) (hp E) =
        halfCycleCode rank (parity D) (p D) (hp D) at h
      simpa only [hparity] using h
    have hwEq := halfCycleCode_injective hc hk (hpar E) (hp E) (hp D)
      ((hv E).trans (hv D).symm) (hcol E)
      (fun i hi hs => hcol D i hi (by simpa only [← hparity] using hs)) hcode
    apply Subtype.ext
    rw [hEq E, hEq D, hwEq, hparity]
  simpa using Fintype.card_le_of_injective encode hinj

private theorem oldCycle_palette {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {c : Sym2 V → Fin m} (hc : Proper G c) {S : Finset (Sym2 V)}
    (hs : OldCycle (G := G) c S) {e : Sym2 V} (he : e ∈ S) :
    IsCycleEdgeSet G S ∧ e ∈ S ∧ ∃ b, b ≠ c e ∧ ∀ f ∈ S, c f = c e ∨ c f = b := by
  obtain ⟨u, p, hp, rfl, hCard⟩ := hs
  obtain ⟨a, b, hab, hcol, _⟩ := cycle_two_colours hc hp (by omega)
  refine ⟨⟨u, p, hp, rfl⟩, he, ?_⟩
  have he' := hcol e (List.mem_toFinset.mp he)
  rcases he' with hea | heb
  · exact ⟨b, by simpa only [hea] using hab.symm,
      fun f hf => by simpa only [hea] using hcol f (List.mem_toFinset.mp hf)⟩
  · exact ⟨a, by simpa only [heb] using hab,
      fun f hf => by simpa only [heb, or_comm] using hcol f (List.mem_toFinset.mp hf)⟩

open scoped Classical in
theorem catalogue_oldCycles_through_card_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → Fin (G.maxDegree + 1)}
    (hc : Proper G c) (e : Sym2 V) :
    ((Finset.univ.filter fun i : BadEvent G c => e ∈ i.support).filter
        fun i => i.kind = .surviving).card ≤ G.maxDegree := by
  classical
  let items := (Finset.univ.filter fun i : BadEvent G c => e ∈ i.support).filter
    fun i => i.kind = .surviving
  have hshape (i : BadEvent G c) (hi : i ∈ items) :
      ∃ s : {S : Finset (Sym2 V) // OldCycle (G := G) c S},
        i = .inr (.inl s) ∧ e ∈ s.val := by
    have hType := (Finset.mem_filter.mp hi).2
    have hEdge := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rcases i with s | (s | s)
    · simp [BadEvent.kind] at hType
    · exact ⟨s, rfl, hEdge⟩
    · simp [BadEvent.kind] at hType
  have hInject : Set.InjOn (BadEvent.support (c := c)) (↑items : Set (BadEvent G c)) := by
    intro i hi j hj heq
    obtain ⟨s, rfl, _⟩ := hshape i hi
    obtain ⟨t, rfl, _⟩ := hshape j hj
    exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext heq)
  have hCount := bichromaticCycleEdgeSets_card_le hc e (items.image BadEvent.support) (by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨s, rfl, he⟩ := hshape i hi
    exact oldCycle_palette hc s.property he)
  rw [Finset.card_image_of_injOn hInject] at hCount
  simpa [items] using hCount

private theorem halfCycle_orient_at_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {m k : ℕ} {c : Sym2 V → Fin m} {S M : Finset (Sym2 V)}
    (h : HalfCycle (G := G) c S M) {u v : V} (he : s(u, v) ∈ S) (hlen : S.card = 2 * k) :
    ∃ (q : G.Walk u u) (parity : ℕ) (a : Fin m),
      q.length = 2 * k ∧ q.getVert 1 = v ∧ parity < 2 ∧
      (∀ i < q.length, i % 2 ≠ parity → c (cycleEdge q i) = a) ∧
      (S, M) = (q.edges.toFinset, maskEdges q parity) := by
  obtain ⟨z, p, hp, rfl, heven, b, a, hb, rfl, hcol⟩ := h
  have hMask (j : ℕ) (hj : j < p.length) :
      cycleEdge p j ∈ maskEdges p b ↔ j % 2 = b := by
    rw [mem_maskEdges]
    refine ⟨?_, fun hpar => ⟨j, hj, hpar, rfl⟩⟩
    rintro ⟨i, hi, hpar, heq⟩
    exact (cycleEdge_injOn hp hi hj heq) ▸ hpar
  obtain ⟨q, hq, hv, hedges, hqLen, parity, hpar, hParity⟩ :=
    normalize_parity_at_edge p hp (List.mem_toFinset.mp he) heven _ hb hMask
  refine ⟨q, parity, a, ?_, hv, hpar, ?_, ?_⟩
  · rwa [hqLen, ← cycleEdges_card hp]
  · intro j hj hNot
    have heq : cycleEdge q j ∈ p.edges := by
      have hmem : cycleEdge q j ∈ q.edges.toFinset := List.mem_toFinset.mpr (cycleEdge_mem q hj)
      rwa [hedges, List.mem_toFinset] at hmem
    obtain ⟨i, hi, heq'⟩ := (p.mk_mem_edges_iff_exists).mp heq
    change cycleEdge p i = cycleEdge q j at heq'
    rw [← heq']
    refine hcol i hi fun hret => hNot ((hParity j hj).mp ?_)
    exact heq' ▸ (hMask i hi).mpr hret
  · refine Prod.ext hedges.symm ?_
    ext f
    constructor
    · intro hf
      have hfq : f ∈ q.edges := by
        have hmem := maskEdges_subset_cycle p b hf
        rwa [← hedges, List.mem_toFinset] at hmem
      induction f using Sym2.ind with
      | h x y =>
        obtain ⟨j, hj, heq⟩ := q.mk_mem_edges_iff_exists.mp hfq
        change cycleEdge q j = s(x, y) at heq
        exact (mem_maskEdges q parity _).mpr ⟨j, hj, (hParity j hj).mp (heq.symm ▸ hf), heq⟩
    · intro hf
      obtain ⟨j, hj, hjpar, rfl⟩ := (mem_maskEdges q parity f).mp hf
      exact (hParity j hj).mpr hjpar

open scoped Classical in
theorem catalogue_halfCycles_through_card_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {c : Sym2 V → Fin m}
    (hc : Proper G c) (hMin : ∀ (x : V) (p : G.Walk x x), p.IsCycle → 20 ≤ p.length)
    (e : Sym2 V) (n : ℕ) :
    ((Finset.univ.filter fun i : BadEvent G c => e ∈ i.support).filter
        fun i => i.kind = .alternating n).card ≤ 2 * G.maxDegree ^ (10 + n - 1) := by
  classical
  induction e using Sym2.ind with
  | h u v =>
    let items := (Finset.univ.filter fun i : BadEvent G c => s(u, v) ∈ i.support).filter
      fun i => i.kind = .alternating n
    let key : BadEvent G c → Finset (Sym2 V) × Finset (Sym2 V)
      | .inr (.inr sm) => sm.val
      | _ => (∅, ∅)
    have hshape (i : BadEvent G c) (hi : i ∈ items) :
        ∃ sm : {SM : Finset (Sym2 V) × Finset (Sym2 V) // HalfCycle (G := G) c SM.1 SM.2},
          i = .inr (.inr sm) ∧ s(u, v) ∈ sm.val.1 ∧ sm.val.1.card / 2 - 10 = n := by
      have hType := (Finset.mem_filter.mp hi).2
      have hEdge := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rcases i with s | (s | sm)
      · simp [BadEvent.kind] at hType
      · simp [BadEvent.kind] at hType
      · exact ⟨sm, rfl, hEdge, by simpa [BadEvent.kind] using hType⟩
    have hInject : Set.InjOn key (↑items : Set (BadEvent G c)) := by
      intro i hi j hj heq
      obtain ⟨s, rfl, _, _⟩ := hshape i hi
      obtain ⟨t, rfl, _, _⟩ := hshape j hj
      exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext heq)
    let rank (x : V) : {y : V // G.Adj x y} ↪ Fin G.maxDegree :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (by
        change Fintype.card (G.neighborSet x) ≤ Fintype.card (Fin G.maxDegree)
        rw [G.card_neighborSet_eq_degree, Fintype.card_fin]
        exact G.degree_le_maxDegree x))
    have hCount := orientedHalfCycleEvents_card_le hc (u := u) (v := v) (k := 10 + n)
      (by omega) rank maskEdges (items.image key) (by
        intro SM hSM
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hSM
        obtain ⟨sm, rfl, he, hKind⟩ := hshape i hi
        have hLen : sm.val.1.card = 2 * (10 + n) := by
          obtain ⟨z, p, hp, hS, hEven, _⟩ := sm.property
          have h := hMin z p hp
          rw [hS, cycleEdges_card hp] at hKind ⊢
          omega
        exact halfCycle_orient_at_edge sm.property he hLen)
    rw [Finset.card_image_of_injOn hInject] at hCount
    simpa [items] using hCount

end ASZ
