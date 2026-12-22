import ASZProof.Recolouring

namespace ASZ

open SimpleGraph

private theorem rotate_to_directed_step {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {z u v : V} (p : G.Walk z z) (hp : p.IsCycle) {j : ℕ} (hj : j < p.length)
    (hu : p.getVert j = u) (hv : p.getVert (j + 1) = v) :
    ∃ q : G.Walk u u, q.IsCycle ∧ q.getVert 1 = v ∧ q.edges ~r p.edges := by
  classical
  have hum : u ∈ p.support := by
    rw [← hu, p.getVert_eq_support_getElem hj.le]
    exact List.getElem_mem _
  have hidx : p.support.idxOf u = j := by
    have hlen : (p.takeUntil u hum).length = j := by
      have hlt : (p.takeUntil u hum).length < p.length := by
        by_cases hu' : u = z
        · rw [p.length_takeUntil hum, hu']
          have hstart : p.support.idxOf z = 0 := by
            cases p <;> simp
          omega
        · exact p.length_takeUntil_lt_length hum hu'
      exact hp.getVert_injOn' (by simp; omega) (by simp; omega)
        ((p.getVert_length_takeUntil hum).trans hu.symm)
    simpa only [p.length_takeUntil hum] using hlen
  refine ⟨p.rotate u hum, hp.rotate hum, ?_, p.rotate_edges u hum⟩
  unfold Walk.rotate
  rw [Walk.getVert_append', ite_eq_left (by rw [p.length_dropUntil hum, hidx]; omega)]
  rw [p.dropUntil_eq_drop hum, Walk.getVert_copy, Walk.drop_getVert, hidx, hv]

theorem normalize_cycle_at_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {z u v : V}
    (p : G.Walk z z) (hp : p.IsCycle) (he : s(u, v) ∈ p.edges) :
    ∃ q : G.Walk u u, q.IsCycle ∧ q.getVert 1 = v ∧
      (q.edges ~r p.edges ∨ q.edges ~r p.edges.reverse) := by
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he
  rw [Walk.getElem_edges hj] at heq
  have hj' : j < p.length := p.length_edges ▸ hj
  have hc : p.getVert j = u ∧ p.getVert (j + 1) = v ∨
      p.getVert j = v ∧ p.getVert (j + 1) = u := by
    simpa only [Prod.swap_prod_mk, Prod.mk.injEq] using
      (Sym2.mk_eq_mk_iff (p := (p.getVert j, p.getVert (j + 1))) (q := (u, v))).mp heq
  rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · obtain ⟨q, hq, hvq, heq⟩ := rotate_to_directed_step p hp hj' hu hv
    exact ⟨q, hq, hvq, Or.inl heq⟩
  · have hjr : p.length - j - 1 < p.reverse.length := by simp; omega
    have hur : p.reverse.getVert (p.length - j - 1) = u := by
      rw [Walk.getVert_reverse, show p.length - (p.length - j - 1) = j + 1 by omega, hu]
    have hvr : p.reverse.getVert (p.length - j - 1 + 1) = v := by
      rw [Walk.getVert_reverse, show p.length - (p.length - j - 1 + 1) = j by omega, hv]
    obtain ⟨q, hq, hvq, hr⟩ := rotate_to_directed_step p.reverse hp.reverse hjr hur hvr
    exact ⟨q, hq, hvq, Or.inr ((p.edges_reverse) ▸ hr)⟩

private theorem parity_on_rotated_list {α : Type*} (P : α → Prop) {xs ys : List α}
    (hr : ys ~r xs) (heven : xs.length % 2 = 0) {b : ℕ} (hb : b < 2)
    (hxs : ∀ (i : ℕ) (hi : i < xs.length), P xs[i] ↔ i % 2 = b) :
    ∃ b' < 2, ∀ (i : ℕ) (hi : i < ys.length), P ys[i] ↔ i % 2 = b' := by
  obtain ⟨n, rfl⟩ := hr.symm
  refine ⟨(b + n) % 2, by omega, ?_⟩
  intro j hj
  rw [List.getElem_rotate, hxs, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)]
  omega

private theorem parity_on_reversed_list {α : Type*} (P : α → Prop) (xs : List α)
    (heven : xs.length % 2 = 0) {b : ℕ} (hb : b < 2)
    (hxs : ∀ (i : ℕ) (hi : i < xs.length), P xs[i] ↔ i % 2 = b) :
    ∀ (i : ℕ) (hi : i < xs.reverse.length), P xs.reverse[i] ↔ i % 2 = 1 - b := by
  intro i hi
  have hi' : i < xs.length := by simpa using hi
  rw [List.getElem_reverse, hxs]
  omega

/-- Rooting at an oriented edge preserves the cycle edge set and the alternating edge mask.
The selected parity label may change under rotation or reversal. -/
theorem normalize_parity_at_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {z u v : V}
    (p : G.Walk z z) (hp : p.IsCycle) (he : s(u, v) ∈ p.edges)
    (heven : p.length % 2 = 0) (P : Sym2 V → Prop) {b : ℕ} (hb : b < 2)
    (hm : ∀ j < p.length, P (cycleEdge p j) ↔ j % 2 = b) :
    ∃ q : G.Walk u u, q.IsCycle ∧ q.getVert 1 = v ∧
      q.edges.toFinset = p.edges.toFinset ∧ q.length = p.length ∧
      ∃ b' < 2, ∀ j < q.length, P (cycleEdge q j) ↔ j % 2 = b' := by
  have hxs (i : ℕ) (hi : i < p.edges.length) : P p.edges[i] ↔ i % 2 = b := by
    rw [Walk.getElem_edges hi]
    exact hm i (p.length_edges ▸ hi)
  obtain ⟨q, hq, hv, hrot⟩ := normalize_cycle_at_edge p hp he
  have hlen : p.edges.length % 2 = 0 := by simpa using heven
  have hperm : q.edges.Perm p.edges := hrot.elim (fun h => h.perm)
    (fun h => h.perm.trans p.edges.reverse_perm)
  have hqLen : q.length = p.length := by simpa using hperm.length_eq
  refine ⟨q, hq, hv, ?_, hqLen, ?_⟩
  · ext e
    simpa only [List.mem_toFinset] using hperm.mem_iff
  have hparity := hrot.elim (fun h => parity_on_rotated_list P h hlen hb hxs) (fun h =>
    parity_on_rotated_list P h (by simpa using hlen) (b := 1 - b) (by omega)
      (parity_on_reversed_list P p.edges hlen hb hxs))
  obtain ⟨b', hb', hm'⟩ := hparity
  refine ⟨b', hb', fun j hj => ?_⟩
  have hj' : j < q.edges.length := by simpa using hj
  have ht := hm' j hj'
  rw [Walk.getElem_edges hj'] at ht
  exact ht

end ASZ
