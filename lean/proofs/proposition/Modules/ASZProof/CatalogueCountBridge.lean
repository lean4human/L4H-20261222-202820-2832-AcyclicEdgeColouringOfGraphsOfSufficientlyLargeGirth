import ASZProof.BadEventCatalogue
import ASZProof.PairCountEvidence
import ASZProof.VizingBridge

open SimpleGraph

namespace ASZ

noncomputable def BadEvent.incidentOfKind {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {c : Sym2 V → Fin k}
    (e : Sym2 V) (t : AcyclicRecolouring.Kind) : Finset (BadEvent G c) :=
  (Finset.univ.filter fun i => e ∈ i.support).filter fun i => i.kind = t

private theorem incidentPair_isIncidentPair {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IncidentPair G S) : IsIncidentPair G S := by
  obtain ⟨u, v, w, huv, huw, hne, rfl⟩ := hS
  have hEdges : s(u, v) ≠ s(u, w) := by
    intro h
    have h' := (Sym2.mk_eq_mk_iff (p := (u, v)) (q := (u, w))).mp h
    rcases h' with h' | h'
    · exact hne (congrArg Prod.snd h')
    · exact G.ne_of_adj huv (congrArg Prod.snd h').symm
  exact ⟨s(u, v), s(u, w), hEdges, huv, huw, ⟨u, by simp, by simp⟩, rfl⟩

theorem pairCatalogueBound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {c : Sym2 V → Fin k} (e : Sym2 V) :
    (BadEvent.incidentOfKind (G := G) (c := c) e .pair).card ≤ 2 * G.maxDegree := by
  classical
  let F := BadEvent.incidentOfKind (G := G) (c := c) e .pair
  have hk (i : BadEvent G c) (hi : i ∈ F) : i.kind = .pair :=
    (Finset.mem_filter.mp hi).2
  have he (i : BadEvent G c) (hi : i ∈ F) : e ∈ i.support :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hinj : Set.InjOn BadEvent.support (↑F : Set (BadEvent G c)) := by
    intro i hi j hj heq
    have hi' := hk i hi
    have hj' := hk j hj
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (Subtype.ext heq)
      | inr b => cases b <;> cases hj'
    | inr a => cases a <;> cases hi'
  have hF (T : Finset (Sym2 V)) (hT : T ∈ F.image BadEvent.support) :
      IsIncidentPair G T ∧ e ∈ T := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, he i hi⟩
    have hi' := hk i hi
    cases i with
    | inl a => exact incidentPair_isIncidentPair a.property
    | inr a => cases a <;> cases hi'
  have hCount := incidentPairs_card_le G e _ hF
  have hImage := Finset.card_image_of_injOn hinj
  exact hImage ▸ hCount

theorem sampling_of_catalogue_counts
    (hs : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : Sym2 V → Fin (G.maxDegree + 1)), Proper G c →
      ∀ e : Sym2 V, (BadEvent.incidentOfKind (G := G) (c := c) e .surviving).card ≤ G.maxDegree)
    (ha : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : Sym2 V → Fin (G.maxDegree + 1)), Proper G c → 2 ≤ G.maxDegree →
      HasGirthBound G 2000 → ∀ (e : Sym2 V) (n : ℕ),
        (BadEvent.incidentOfKind (G := G) (c := c) e (.alternating n)).card ≤
          2 * G.maxDegree ^ (10 + n - 1)) :
    SuccessfulSampling 2000 := by
  classical
  intro V _ G _ hd hg c hc
  have hd' : (2 : ℝ) ≤ G.maxDegree := by exact_mod_cast hd
  obtain ⟨ω, hω⟩ := RecolouringProbability.existsSelectionOfCounts hd'
    (fun i : BadEvent G c => i.support) (fun i => i.local) BadEvent.measurableLocal
    BadEvent.kind
    (fun e => by exact_mod_cast pairCatalogueBound (G := G) (c := c) e)
    (fun e => by exact_mod_cast hs V G c hc e)
    (fun e n => by exact_mod_cast ha V G c hc hd hg e n)
    (BadEvent.localMass hd' hg)
  exact ⟨ω, matching_and_avoids_of_catalogue hω⟩

end ASZ
