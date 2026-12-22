import Target
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fin.SuccPred

namespace ASZ

open SimpleGraph

def Proper {V : Type} (G : SimpleGraph V) {K : Type} (c : Sym2 V → K) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

def Matching {V : Type} (G : SimpleGraph V) (select : Sym2 V → Bool) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
    ¬(select s(u, v) = true ∧ select s(u, w) = true)

def recolour {V : Type} {k : ℕ} (c : Sym2 V → Fin k) (select : Sym2 V → Bool) :
    Sym2 V → Fin (k + 1) :=
  fun e => if select e = true then Fin.last k else (c e).castSucc

theorem recolour_proper {V : Type} {G : SimpleGraph V} {k : ℕ} {c : Sym2 V → Fin k}
    {select : Sym2 V → Bool} (hc : Proper G c) (hm : Matching G select) :
    Proper G (recolour c select) := by
  intro u v w huv huw hne heq
  cases hv : select s(u, v) <;> cases hw : select s(u, w)
  · exact hc u v w huv huw hne <| Fin.castSucc_injective k
      (by simpa only [recolour, hv, hw, Bool.false_eq_true, ite_false] using heq)
  · simp [recolour, hv, hw] at heq
  · have hh := heq.symm
    simp [recolour, hv, hw] at hh
  · exact hm u v w huv huw hne ⟨hv, hw⟩

def cycleEdge {V : Type} {G : SimpleGraph V} {v : V} (p : G.Walk v v) (i : ℕ) :
    Sym2 V := s(p.getVert i, p.getVert (i + 1))

theorem cycleEdge_mem {V : Type} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) {i : ℕ} (hi : i < p.length) : cycleEdge p i ∈ p.edges := by
  have hi' : i < p.edges.length := p.length_edges.symm ▸ hi
  rw [cycleEdge, ← SimpleGraph.Walk.getElem_edges hi']
  exact List.getElem_mem hi'

theorem cycleEdge_colours_ne {V : Type} {G : SimpleGraph V} {v : V} {K : Type}
    {c : Sym2 V → K} (hc : Proper G c) {p : G.Walk v v} (hp : p.IsCycle)
    {i : ℕ} (hi : i + 1 < p.length) : c (cycleEdge p i) ≠ c (cycleEdge p (i + 1)) := by
  have he := hp.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)
  rw [Nat.add_sub_cancel] at he
  rw [cycleEdge, cycleEdge, Sym2.eq_swap (a := p.getVert i) (b := p.getVert (i + 1))]
  exact hc (p.getVert (i + 1)) (p.getVert i) (p.getVert (i + 2))
      (p.adj_getVert_succ (i := i) (by omega)).symm (p.adj_getVert_succ hi) he

theorem cycleEdge_last_first_ne {V : Type} {G : SimpleGraph V} {v : V} {K : Type}
    {c : Sym2 V → K} (hc : Proper G c) {p : G.Walk v v} (hp : p.IsCycle) :
    c (cycleEdge p (p.length - 1)) ≠ c (cycleEdge p 0) := by
  have hlen := hp.three_le_length
  have hlast := p.adj_getVert_succ (i := p.length - 1) (by omega)
  rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hlast
  have hfirst := p.adj_getVert_succ (i := 0) (by omega)
  rw [p.getVert_zero] at hfirst
  have h := hc v p.penultimate p.snd hlast.symm hfirst hp.snd_ne_penultimate.symm
  rwa [cycleEdge, cycleEdge, show p.length - 1 + 1 = p.length by omega, p.getVert_length,
    p.getVert_zero, Sym2.eq_swap (a := p.getVert (p.length - 1)) (b := v)]

theorem two_colour_cycle_alternates {V : Type} {G : SimpleGraph V} {v : V}
    {K : Type} {c : Sym2 V → K} (hc : Proper G c) {p : G.Walk v v}
    (hp : p.IsCycle) {a b : K}
    (hcol : ∀ e ∈ p.edges, c e = a ∨ c e = b) (hfirst : c (cycleEdge p 0) = a) :
    p.length % 2 = 0 ∧
      ∀ i < p.length, c (cycleEdge p i) = if i % 2 = 0 then a else b := by
  classical
  have halt : ∀ i < p.length, c (cycleEdge p i) = if i % 2 = 0 then a else b := by
    intro i
    induction i with
    | zero => intro _; simpa using hfirst
    | succ i ih =>
      intro hi
      have hne := cycleEdge_colours_ne hc hp hi
      have hc' := hcol _ (cycleEdge_mem p hi)
      rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · rw [ih (by omega), ite_eq_left hp] at hne
        simp [show (i + 1) % 2 ≠ 0 by omega, hc'.resolve_left (Ne.symm hne)]
      · rw [ih (by omega), ite_eq_right (by omega : i % 2 ≠ 0)] at hne
        simp [show (i + 1) % 2 = 0 by omega, hc'.resolve_right (Ne.symm hne)]
  refine ⟨?_, halt⟩
  have hlen := hp.three_le_length
  have hne := cycleEdge_last_first_ne hc hp
  by_contra h
  rw [halt (p.length - 1) (by omega), ite_eq_left (by omega), hfirst] at hne
  exact hne rfl

theorem cycle_two_colours {V : Type} {G : SimpleGraph V} {v : V} {K : Type}
    [DecidableEq K] {c : Sym2 V → K} (hc : Proper G c) {p : G.Walk v v} (hp : p.IsCycle)
    (hcard : ¬ 3 ≤ (p.edges.map c).toFinset.card) :
    ∃ a b : K, a ≠ b ∧ (∀ e ∈ p.edges, c e = a ∨ c e = b) ∧ c (cycleEdge p 0) = a := by
  have hlen := hp.three_le_length
  let a := c (cycleEdge p 0)
  let b := c (cycleEdge p 1)
  have hne : a ≠ b := cycleEdge_colours_ne hc hp (i := 0) (by omega)
  let colourset := (p.edges.map c).toFinset
  have ha : a ∈ colourset := List.mem_toFinset.mpr
    (List.mem_map_of_mem (f := c) (cycleEdge_mem p (i := 0) (by omega)))
  have hb : b ∈ colourset := List.mem_toFinset.mpr
    (List.mem_map_of_mem (f := c) (cycleEdge_mem p (i := 1) (by omega)))
  have hsub : ({a, b} : Finset K) ⊆ colourset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hcard' : colourset.card ≤ ({a, b} : Finset K).card := by
    rw [Finset.card_pair hne]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hcard)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard'
  refine ⟨a, b, hne, ?_, rfl⟩
  intro e he
  have hmem : c e ∈ colourset := List.mem_toFinset.mpr (List.mem_map_of_mem (f := c) he)
  rw [← heq] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

def TypeII {V : Type} {G : SimpleGraph V} {v : V} {k : ℕ}
    (c : Sym2 V → Fin k) (select : Sym2 V → Bool) (p : G.Walk v v) : Prop :=
  (p.edges.map c).toFinset.card ≤ 2 ∧ ∀ e ∈ p.edges, select e = false

def TypeIII {V : Type} {G : SimpleGraph V} {v : V} {k : ℕ}
    (c : Sym2 V → Fin k) (select : Sym2 V → Bool) (p : G.Walk v v) : Prop :=
  p.length % 2 = 0 ∧ ∃ (a : Fin k) (parity : ℕ), parity < 2 ∧
    ∀ i < p.length, if i % 2 = parity
      then select (cycleEdge p i) = false ∧ c (cycleEdge p i) = a
      else select (cycleEdge p i) = true

theorem recolour_eq_last_iff {V : Type} {k : ℕ} (c : Sym2 V → Fin k)
    (select : Sym2 V → Bool) (e : Sym2 V) :
    recolour c select e = Fin.last k ↔ select e = true := by
  cases he : select e <;> simp [recolour, he, Fin.castSucc_ne_last]

theorem recolour_eq_old_iff {V : Type} {k : ℕ} (c : Sym2 V → Fin k)
    (select : Sym2 V → Bool) (e : Sym2 V) (a : Fin k) :
    recolour c select e = a.castSucc ↔ select e = false ∧ c e = a := by
  cases he : select e <;> simp [recolour, he, Ne.symm (Fin.castSucc_ne_last a)]

theorem recolour_acyclic_of_avoids {V : Type} {G : SimpleGraph V} {k : ℕ}
    {c : Sym2 V → Fin k} {select : Sym2 V → Bool} (hc : Proper G c) (hm : Matching G select)
    (hII : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TypeII c select p)
    (hIII : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ TypeIII c select p) :
    acyclicEdgeColouring G (recolour c select) := by
  refine ⟨recolour_proper hc hm, ?_⟩
  intro v p hp
  by_contra hcard
  obtain ⟨a, b, hab, hcol, hfirst⟩ :=
    cycle_two_colours (recolour_proper hc hm) hp hcard
  by_cases ha : a = Fin.last k
  · have hb : b ≠ Fin.last k := by simpa [ha] using Ne.symm hab
    let old : Fin k := ⟨b.val, by
      have hb' : b.val ≠ k := fun h => hb (Fin.ext h)
      have := b.isLt
      omega⟩
    have hcast : old.castSucc = b := Fin.ext rfl
    obtain ⟨hEven, halt⟩ := two_colour_cycle_alternates (recolour_proper hc hm) hp hcol hfirst
    refine hIII v p hp ⟨hEven, old, 1, by omega, ?_⟩
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · simpa [show i % 2 ≠ 1 by omega] using
        (recolour_eq_last_iff c select _).mp (by simpa [hi0, ha] using halt i hi)
    · simpa only [hi1, ite_eq_left] using
        (recolour_eq_old_iff c select _ old).mp (by simpa [hi1, hcast] using halt i hi)
  · by_cases hb : b = Fin.last k
    · let old : Fin k := ⟨a.val, by
        have ha' : a.val ≠ k := fun h => ha (Fin.ext h)
        have := a.isLt
        omega⟩
      have hcast : old.castSucc = a := Fin.ext rfl
      obtain ⟨hEven, halt⟩ := two_colour_cycle_alternates (recolour_proper hc hm) hp hcol hfirst
      refine hIII v p hp ⟨hEven, old, 0, by omega, ?_⟩
      intro i hi
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · simpa only [hi0, ite_eq_left] using
          (recolour_eq_old_iff c select _ old).mp (by simpa [hi0, hcast] using halt i hi)
      · simpa [show i % 2 ≠ 0 by omega] using
          (recolour_eq_last_iff c select _).mp (by simpa [hi1, hb] using halt i hi)
    · let oldA : Fin k := ⟨a.val, by
        have ha' : a.val ≠ k := fun h => ha (Fin.ext h)
        have := a.isLt
        omega⟩
      let oldB : Fin k := ⟨b.val, by
        have hb' : b.val ≠ k := fun h => hb (Fin.ext h)
        have := b.isLt
        omega⟩
      have hcastA : oldA.castSucc = a := Fin.ext rfl
      have hcastB : oldB.castSucc = b := Fin.ext rfl
      have hprev (e : Sym2 V) (he : e ∈ p.edges) :
          select e = false ∧ (c e = oldA ∨ c e = oldB) := by
        rcases hcol e he with h | h
        · obtain ⟨hs, hc'⟩ := (recolour_eq_old_iff c select e oldA).mp (h.trans hcastA.symm)
          exact ⟨hs, Or.inl hc'⟩
        · obtain ⟨hs, hc'⟩ := (recolour_eq_old_iff c select e oldB).mp (h.trans hcastB.symm)
          exact ⟨hs, Or.inr hc'⟩
      refine hII v p hp ⟨?_, fun e he => (hprev e he).1⟩
      refine (Finset.card_le_card (t := {oldA, oldB}) ?_).trans Finset.card_le_two
      intro colour hcolour
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcolour)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (hprev e he).2

end ASZ
