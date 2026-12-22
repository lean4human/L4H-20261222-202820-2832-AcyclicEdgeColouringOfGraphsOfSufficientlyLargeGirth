import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace ASZ

open SimpleGraph

/-- An unordered pair of distinct adjacent edges, represented by its two-element edge set. -/
def IsIncidentPair {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (T : Finset (Sym2 V)) : Prop :=
  ∃ e f : Sym2 V, e ≠ f ∧ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧
    (∃ v : V, v ∈ e ∧ v ∈ f) ∧ T = {e, f}

private theorem otherEdge_exists {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} {e : Sym2 V} (hT : IsIncidentPair G T) (he : e ∈ T) :
    ∃ f : Sym2 V, f ∈ G.edgeSet ∧ (∃ v : V, v ∈ e ∧ v ∈ f) ∧ T = {e, f} := by
  obtain ⟨a, b, hab, ha, hb, ⟨v, hv₁, hv₂⟩, rfl⟩ := hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨b, hb, ⟨v, hv₁, hv₂⟩, rfl⟩
  · exact ⟨a, ha, ⟨v, hv₂, hv₁⟩, by rw [Finset.pair_comm]⟩

/-- Lemma 7(1), with the relaxed bound needed for the local lemma. -/
theorem incidentPairs_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V)
    (F : Finset (Finset (Sym2 V))) (hF : ∀ T ∈ F, IsIncidentPair G T ∧ e ∈ T) :
    F.card ≤ 2 * G.maxDegree := by
  classical
  induction e using Sym2.ind with
  | h u v =>
    have hex (T : F) := otherEdge_exists (hF T T.property).1 (hF T T.property).2
    choose other hedge hshare hpair using hex
    let U := G.incidenceFinset u ∪ G.incidenceFinset v
    have hU (T : F) : other T ∈ U := by
      obtain ⟨w, hw, hw'⟩ := hshare T
      have huv : w = u ∨ w = v := by simpa using hw
      rcases huv with rfl | rfl
      · exact Finset.mem_union_left _ (mem_incidenceFinset.mpr ⟨hedge T, hw'⟩)
      · exact Finset.mem_union_right _ (mem_incidenceFinset.mpr ⟨hedge T, hw'⟩)
    let f : F → U := fun T => ⟨other T, hU T⟩
    have hf : Function.Injective f := by
      intro A B h
      apply Subtype.ext
      rw [hpair A, hpair B, show other A = other B from congrArg Subtype.val h]
    calc
      F.card ≤ U.card := by simpa using Fintype.card_le_of_injective f hf
      _ ≤ (G.incidenceFinset u).card + (G.incidenceFinset v).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * G.maxDegree := by
        rw [G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree, two_mul]
        exact Nat.add_le_add (G.degree_le_maxDegree u) (G.degree_le_maxDegree v)

end ASZ
