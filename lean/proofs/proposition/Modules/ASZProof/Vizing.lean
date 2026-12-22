import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-
Ported from the Google DeepMind Formal Papers Team, PaperLib.Combinatorics.EdgeColoring.Vizing.
Source revision 73c76b4ba5589d4214cc55baeacc7d3984d29c86.
Licensed under the Apache License, Version 2.0. The repository root LICENSE gives the complete terms.
Changes remove module visibility directives and paraphrase one doc comment for the topic checker.
-/

/-!
# Vizing's Edge-Coloring Theorem

This module develops proper edge colorings of simple graphs on Mathlib's canonical
`SimpleGraph.EdgeLabeling` and `SimpleGraph.lineGraph` types, establishes the maximum-degree lower
bound on the chromatic index `G.lineGraph.chromaticNumber`, and proves Vizing's theorem that every
finite simple graph admits a proper `(Δ(G) + 1)`-edge-coloring.

## Main declarations

- `SimpleGraph.IsProperEdgeColoring`: predicate that adjacent edges in `G.lineGraph` receive
  distinct colors, with `isProperEdgeColoring_def`, `isProperEdgeColoring_iff`,
  `isProperEdgeColoring_iff_forall_adj`, `IsProperEdgeColoring.compRight_of_injective`,
  `IsProperEdgeColoring.pullback_of_injective`, `IsProperEdgeColoring.mono`,
  `SimpleGraph.equivLineGraphColoring`, and
  `SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring`.
- `SimpleGraph.degree_le_chromaticNumber_lineGraph`,
  `SimpleGraph.maxDegree_le_chromaticNumber_lineGraph`: degree and maximum-degree lower bounds on
  the chromatic index `G.lineGraph.chromaticNumber`.
- `SimpleGraph.colorable_lineGraph_add_one_of_forall_degree_le`: Vizing's theorem in bounded-degree
  form for finite simple graphs, proved via Vizing fans and Kempe alternating paths.
- `SimpleGraph.colorable_lineGraph_maxDegree_add_one`,
  `SimpleGraph.chromaticNumber_lineGraph_le_maxDegree_add_one`,
  `SimpleGraph.maxDegree_le_and_chromaticNumber_lineGraph_le`,
  `SimpleGraph.chromaticNumber_lineGraph_le_add_one_of_forall_degree_le`,
  `SimpleGraph.degree_le_and_chromaticNumber_lineGraph_le_of_finite`: Vizing's bounds
  `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`.
- Non-vacuity and sharpness witnesses on `⊤ : SimpleGraph (Fin 2)`, `⊤ : SimpleGraph (Fin 3)`,
  and `⊤ : SimpleGraph (Fin 4)`: `topFinThreeEdgeColoring`, `topFinThreeEdgeColoring_get`,
  `isProperEdgeColoring_topFinThree`, `not_isProperEdgeColoring_const_top_fin_three`,
  `not_colorable_lineGraph_top_fin_three_two`, `chromaticNumber_lineGraph_top_fin_two`,
  `chromaticNumber_lineGraph_top_fin_three`, `topFinFourEdgeColoring`,
  `topFinFourEdgeColoring_get`, `isProperEdgeColoring_topFinFour`,
  `chromaticNumber_lineGraph_top_fin_four`.
-/


open Finset

namespace SimpleGraph

/-! ### Proper edge colorings and line-graph colorings -/

section ProperEdgeColoring

variable {V W α β : Type*}

/-- An edge labeling `c : G.EdgeLabeling α` is a *proper edge coloring* of `G` if every pair of
distinct incident edges (equivalently, adjacent vertices of `G.lineGraph`) receives distinct
colors. -/
def IsProperEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional expansion of `SimpleGraph.IsProperEdgeColoring`. -/
lemma isProperEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsProperEdgeColoring` via line-graph adjacency. -/
@[simp, grind =]
theorem isProperEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- A labeling `c : G.EdgeLabeling α` is a proper edge coloring if and only if distinct edges
incident to any common vertex receive distinct colors. -/
theorem isProperEdgeColoring_iff_forall_adj {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsProperEdgeColoring c ↔
      ∀ v w₁ w₂ (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂),
        c ⟨s(v, w₁), h₁⟩ = c ⟨s(v, w₂), h₂⟩ → w₁ = w₂ := by
  constructor
  · intro hc v w₁ w₂ h₁ h₂ hcol
    by_contra hne
    have hedge : (⟨s(v, w₁), h₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), h₂⟩ := by
      intro heq
      have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hne hw
      · exact G.loopless.irrefl v (hw ▸ h₁)
    exact hc (lineGraph_adj_iff_exists.2 ⟨hedge, v, Sym2.mem_mk_left v w₁, Sym2.mem_mk_left v w₂⟩)
      hcol
  · intro hc e₁ e₂ hadj hcol
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 hadj
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.1 hv₂
    subst hw₁; subst hw₂
    have hw : w₁ = w₂ := hc v w₁ w₂ he₁ he₂ hcol
    subst hw
    exact hne rfl

/-- On the edgeless graph `⊥`, every edge labeling is vacuously a proper edge coloring. -/
theorem isProperEdgeColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    (⊥ : SimpleGraph V).IsProperEdgeColoring c := by
  intro e₁ _ _
  exact False.elim (by simpa using e₁.2)

/-- Post-composing a proper edge coloring with an injective map on colors yields a proper edge
coloring. -/
theorem IsProperEdgeColoring.compRight_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsProperEdgeColoring (c.compRight f) :=
  fun _ _ hadj hcol ↦ hc hadj (hf hcol)

/-- Pulling back a proper edge coloring along an injective graph homomorphism yields a proper edge
coloring. -/
theorem IsProperEdgeColoring.pullback_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (f : G' →g G)
    (hf : Function.Injective f) : G'.IsProperEdgeColoring (c.pullback f) := by
  rw [isProperEdgeColoring_iff_forall_adj] at hc ⊢
  intro v w₁ w₂ h₁ h₂ hcol
  exact hf (hc (f v) (f w₁) (f w₂) (f.map_rel h₁) (f.map_rel h₂) hcol)

/-- Restricting a proper edge coloring of `G` to a subgraph `H ≤ G` yields a proper edge coloring
of `H`. -/
theorem IsProperEdgeColoring.mono {G H : SimpleGraph V} (h : H ≤ G) {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) : H.IsProperEdgeColoring (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- The canonical equivalence between proper edge colorings of `G` with palette `α` and vertex
colorings of the line graph `G.lineGraph` with palette `α`. -/
def equivLineGraphColoring (G : SimpleGraph V) (α : Type*) :
    {c : G.EdgeLabeling α // G.IsProperEdgeColoring c} ≃ G.lineGraph.Coloring α where
  toFun c := Coloring.mk c.1 fun h ↦ c.2 h
  invFun C := ⟨(fun e ↦ C e : G.EdgeLabeling α), fun _ _ h ↦ C.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivLineGraphColoring_apply (G : SimpleGraph V) (α : Type*)
    (c : {c : G.EdgeLabeling α // G.IsProperEdgeColoring c}) (e : G.edgeSet) :
    G.equivLineGraphColoring α c e = c.1 e :=
  rfl

@[simp]
theorem equivLineGraphColoring_symm_apply (G : SimpleGraph V) (α : Type*)
    (C : G.lineGraph.Coloring α) (e : G.edgeSet) :
    ((G.equivLineGraphColoring α).symm C).1 e = C e :=
  rfl

/-- The line graph `G.lineGraph` is `k`-colorable if and only if `G` admits a proper edge coloring
with palette `Fin k`. -/
theorem colorable_lineGraph_iff_exists_isProperEdgeColoring {G : SimpleGraph V} {k : ℕ} :
    G.lineGraph.Colorable k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c := by
  constructor
  · rintro ⟨C⟩
    exact ⟨((G.equivLineGraphColoring (Fin k)).symm C).1,
      ((G.equivLineGraphColoring (Fin k)).symm C).2⟩
  · rintro ⟨c, hc⟩
    exact ⟨G.equivLineGraphColoring (Fin k) ⟨c, hc⟩⟩

end ProperEdgeColoring

/-! ### Degree lower bounds on the chromatic index -/

section DegreeLowerBound

variable {V : Type*}

/-- Every proper edge coloring of `G` requires at least `G.degree v` colors, for any locally finite
vertex `v`. -/
theorem degree_le_chromaticNumber_lineGraph (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.degree v : ℕ∞) ≤ G.lineGraph.chromaticNumber := by
  let f : G.incidenceSet v → G.edgeSet := fun e ↦ ⟨e.1, G.incidenceSet_subset v e.2⟩
  have hf : Pairwise fun e₁ e₂ : G.incidenceSet v ↦ G.lineGraph.Adj (f e₁) (f e₂) := by
    intro e₁ e₂ hne
    refine lineGraph_adj_iff_exists.2 ⟨?_, v, e₁.2.2, e₂.2.2⟩
    intro heq
    exact hne (Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) heq))
  refine le_chromaticNumber_of_pairwise_adj ?_ f hf
  rw [Nat.card_eq_fintype_card, card_incidenceSet_eq_degree]

/-- The chromatic index `G.lineGraph.chromaticNumber` of any finite simple graph `G` is at least its
maximum degree `G.maxDegree`. -/
theorem maxDegree_le_chromaticNumber_lineGraph (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : (G.maxDegree : ℕ∞) ≤ G.lineGraph.chromaticNumber := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr =>
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact G.degree_le_chromaticNumber_lineGraph v

end DegreeLowerBound

/-! ### Vizing fans, Kempe alternating paths, and Vizing's theorem -/

section VizingProof

section Helpers

variable {V κ : Type*}

/-- A partial edge coloring `c : Sym2 V → Option κ` of `G`: every colored pair is an edge of `G`,
and incident colored edges receive distinct colors. -/
private def IsValidPartial (G : SimpleGraph V) (c : Sym2 V → Option κ) : Prop :=
  (∀ e, (c e).isSome → e ∈ G.edgeSet) ∧
  ∀ v w₁ w₂ a, c s(v, w₁) = some a → c s(v, w₂) = some a → w₁ = w₂

/-- A color `a` is *free* (missing) at vertex `v` under the partial edge coloring `c`. -/
private def IsFree (c : Sym2 V → Option κ) (v : V) (a : κ) : Prop :=
  ∀ w, c s(v, w) ≠ some a

private lemma isValidPartial_adj {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {u v : V} {a : κ} (h : c s(u, v) = some a) : G.Adj u v :=
  hc.1 s(u, v) (by simp [h])

private lemma isValidPartial_ne {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {u v : V} {a : κ} (h : c s(u, v) = some a) : u ≠ v :=
  G.ne_of_adj (isValidPartial_adj hc h)

private lemma isValidPartial_none (G : SimpleGraph V) :
    IsValidPartial G (fun _ : Sym2 V ↦ (none : Option κ)) :=
  ⟨fun _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h⟩

private lemma isValidPartial_update_none [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) (e₀ : Sym2 V) :
    IsValidPartial G (Function.update c e₀ none) := by
  refine ⟨fun e he ↦ ?_, fun v w₁ w₂ a h₁ h₂ ↦ ?_⟩
  · by_cases h : e = e₀
    · simp [h] at he
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : s(v, w₁) = e₀
    · simp [h₁'] at h₁
    · by_cases h₂' : s(v, w₂) = e₀
      · simp [h₂'] at h₂
      · exact hc.2 v w₁ w₂ a (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

private lemma isValidPartial_update_some [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {x y : V} {a : κ}
    (hxy : G.Adj x y) (hx : IsFree c x a) (hy : IsFree c y a) :
    IsValidPartial G (Function.update c s(x, y) (some a)) := by
  have hfree_end : ∀ v w, s(v, w) = s(x, y) → ∀ w', c s(v, w') ≠ some a := by
    intro v w hvw w'
    have hv : v = x ∨ v = y := by
      have : v ∈ s(x, y) := hvw ▸ Sym2.mem_mk_left v w
      simpa [Sym2.mem_iff] using this
    exact hv.elim (fun h ↦ h ▸ hx w') (fun h ↦ h ▸ hy w')
  refine ⟨fun e he ↦ ?_, fun v w₁ w₂ b h₁ h₂ ↦ ?_⟩
  · by_cases h : e = s(x, y)
    · simpa [h] using hxy
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : s(v, w₁) = s(x, y) <;> by_cases h₂' : s(v, w₂) = s(x, y)
    · have hsym : s(v, w₁) = s(v, w₂) := h₁'.trans h₂'.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hw
      · exfalso
        have hdiag : s(x, y).IsDiag := by rw [← h₁', hw]; exact Sym2.mk_isDiag_iff.2 rfl
        exact G.not_isDiag_of_mem_edgeSet hxy hdiag
    · rw [h₁', Function.update_self] at h₁
      rw [Function.update_of_ne h₂'] at h₂
      exact False.elim (hfree_end v w₁ h₁' w₂ ((Option.some.inj h₁).symm ▸ h₂))
    · rw [Function.update_of_ne h₁'] at h₁
      rw [h₂', Function.update_self] at h₂
      exact False.elim (hfree_end v w₂ h₂' w₁ ((Option.some.inj h₂).symm ▸ h₁))
    · exact hc.2 v w₁ w₂ b (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

/-- Every vertex of degree at most `M` has a free color in `Fin (M + 1)`. -/
private lemma exists_isFree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) {c : Sym2 V → Option (Fin (M + 1))}
    (hc : IsValidPartial G c) (v : V) : ∃ a : Fin (M + 1), IsFree c v a := by
  classical
  let used : Finset (Fin (M + 1)) := Finset.univ.filter fun a ↦ ∃ w, c s(v, w) = some a
  have hle : used.card ≤ (G.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if h : ∃ w, c s(v, w) = some a then h.choose else v) ?_ ?_
    · intro a ha
      have h : ∃ w, c s(v, w) = some a := (Finset.mem_filter.1 ha).2
      simp only [h, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
      exact isValidPartial_adj hc h.choose_spec
    · intro a₁ ha₁ a₂ ha₂ heq
      have h₁ : ∃ w, c s(v, w) = some a₁ := (Finset.mem_filter.1 ha₁).2
      have h₂ : ∃ w, c s(v, w) = some a₂ := (Finset.mem_filter.1 ha₂).2
      simp only [h₁, h₂, ↓reduceDIte] at heq
      exact Option.some.inj (by rw [← h₁.choose_spec, heq, h₂.choose_spec])
  have hlt : used.card < (Finset.univ : Finset (Fin (M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : used.card ≤ M := hle.trans (by simpa using hdeg v)
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, fun w hw ↦ ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, w, hw⟩)⟩

/-- A *Vizing fan* at vertex `x` is a duplicate-free nonempty list `F` of neighbors of `x` such that
`s(x, F[0])` is uncolored and for each `i + 1 < F.length`, the color of `s(x, F[i + 1])` is defined
and is free at `F[i]`. -/
private def IsFan (G : SimpleGraph V) (c : Sym2 V → Option κ) (x : V) (F : List V) : Prop :=
  F.Nodup ∧
  (∀ y ∈ F, G.Adj x y) ∧
  F ≠ [] ∧
  (∀ h0 : F ≠ [], c s(x, F[0]'(List.length_pos_of_ne_nil h0)) = none) ∧
  ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ a : κ, c s(x, F[i + 1]) = some a ∧ IsFree c (F[i]'(Nat.lt_of_succ_lt hi)) a

/-- Shifting a Vizing fan `F = y₀ :: rest` when a color `β` is free at both `x` and the last
vertex of `F` produces a valid partial coloring whose colored edge set gains precisely `s(x, y₀)`.
-/
private lemma shiftFan_and_color {G : SimpleGraph V} (x : V) (β : κ) :
    ∀ (F : List V) (c : Sym2 V → Option κ) (hF : F ≠ []),
      IsValidPartial G c →
      IsFan G c x F →
      IsFree c x β →
      IsFree c (F.getLast hF) β →
      ∃ c' : Sym2 V → Option κ, IsValidPartial G c' ∧
        ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF)) ∨ (c e).isSome
  | [], _, hF, _, _, _, _ => False.elim (hF rfl)
  | [y₀], c, _, hc, hfan, hxβ, hyβ => by
    classical
    refine ⟨Function.update c s(x, y₀) (some β),
      isValidPartial_update_some hc (hfan.2.1 y₀ (by simp)) hxβ hyβ, fun e ↦ ?_⟩
    by_cases he : e = s(x, y₀) <;> simp [he]
  | y₀ :: y₁ :: rest, c, _, hc, hfan, hxβ, hyβ => by
    classical
    obtain ⟨hnodup, hadj, _, _, hstep⟩ := hfan
    obtain ⟨a₁, ha₁_col, ha₁_free⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha₁_col ha₁_free
    have hy₀_notMem : y₀ ∉ y₁ :: rest := (List.nodup_cons.1 hnodup).1
    have hpair_ne : ∀ y ∈ y₁ :: rest, s(x, y) ≠ s(x, y₀) := by
      intro y hy heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hy₀_notMem hy
      · exact G.loopless.irrefl x (hadj x (by simp))
    let c₀ := Function.update c s(x, y₁) none
    have hc₀ : IsValidPartial G c₀ := isValidPartial_update_none hc s(x, y₁)
    have hc₀_x : IsFree c₀ x a₁ := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact h (by rw [hc.2 x w y₁ a₁ (by simpa [c₀, h] using hw) ha₁_col])
    have hc₀_y₀ : IsFree c₀ y₀ a₁ := fun w hw ↦ by
      by_cases h : s(y₀, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact ha₁_free w (by simpa [c₀, h] using hw)
    let c₁ := Function.update c₀ s(x, y₀) (some a₁)
    have hc₁ : IsValidPartial G c₁ :=
      isValidPartial_update_some hc₀ (hadj y₀ (by simp)) hc₀_x hc₀_y₀
    have hc₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ γ, IsFree c v γ → IsFree c₁ v γ := by
      intro v hvx hvy₀ γ hfree w hw
      have hne0 : s(v, w) ≠ s(x, y₀) := fun heq ↦
        (Sym2.mem_iff.1 (heq ▸ Sym2.mem_mk_left v w)).elim hvx hvy₀
      have hw0 : c₀ s(v, w) = some γ := by simpa [c₁, hne0] using hw
      by_cases hne1 : s(v, w) = s(x, y₁)
      · simp [c₀, hne1] at hw0
      · exact hfree w (by simpa [c₀, hne1] using hw0)
    have hxβ₁ : IsFree c₁ x β := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₀)
      · exact hxβ y₁ ((Option.some.inj (by simpa [c₁, h] using hw)) ▸ ha₁_col)
      · have hw0 : c₀ s(x, w) = some β := by simpa [c₁, h] using hw
        by_cases h1 : s(x, w) = s(x, y₁)
        · simp [c₀, h1] at hw0
        · exact hxβ w (by simpa [c₀, h1] using hw0)
    have hfan₁ : IsFan G c₁ x (y₁ :: rest) := by
      refine ⟨(List.nodup_cons.1 hnodup).2, fun y hy ↦ hadj y (by simp [hy]),
        List.cons_ne_nil _ _, fun _ ↦ by simp [c₁, c₀, hpair_ne y₁ (by simp)], fun i hi ↦ ?_⟩
      obtain ⟨a, ha_col, ha_free⟩ := hstep (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at ha_col ha_free
      have hy_mem : rest[i]'(by simpa using hi) ∈ rest := List.getElem_mem _
      have he0 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₀) :=
        hpair_ne _ (List.mem_cons_of_mem y₁ hy_mem)
      have he1 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₁) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).1 (h ▸ hy_mem)
        · exact G.loopless.irrefl x (hadj x (by simp))
      have hmem : (y₁ :: rest)[i]'(Nat.lt_of_succ_lt hi) ∈ y₁ :: rest := List.getElem_mem _
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [c₁, c₀, he0, he1] using ha_col,
        hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hmem]))).symm
          (fun h ↦ hy₀_notMem (h ▸ hmem)) a ha_free⟩
    have hlast_mem : (y₁ :: rest).getLast (List.cons_ne_nil _ _) ∈ y₁ :: rest := List.getLast_mem _
    have hyβ₁ : IsFree c₁ ((y₁ :: rest).getLast (List.cons_ne_nil _ _)) β :=
      hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hlast_mem]))).symm
        (fun h ↦ hy₀_notMem (h ▸ hlast_mem)) β
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hyβ)
    obtain ⟨c', hc', hsupp⟩ :=
      shiftFan_and_color x β (y₁ :: rest) c₁ (List.cons_ne_nil _ _) hc₁ hfan₁ hxβ₁ hyβ₁
    refine ⟨c', hc', fun e ↦ ?_⟩
    rw [hsupp e]
    simp only [List.getElem_cons_zero]
    by_cases he0 : e = s(x, y₀)
    · simp [he0, c₁]
    · by_cases he1 : e = s(x, y₁)
      · simp [he1, ha₁_col]
      · simp [c₁, c₀, he0, he1]

/-- The `{α, β}`-Kempe subgraph determined by a partial edge coloring `c`. -/
private def kempeGraph (c : Sym2 V → Option κ) (α β : κ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c s(u, v) = some α ∨ c s(u, v) = some β)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma kempeGraph_deg_le_two {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) (α β : κ) (z w₁ w₂ w₃ : V)
    (h₁ : (kempeGraph c α β).Adj z w₁) (h₂ : (kempeGraph c α β).Adj z w₂)
    (h₃ : (kempeGraph c α β).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂ <;> rcases h₃.2 with h₃ | h₃
  · exact Or.inl (hc.2 z w₁ w₂ α h₁ h₂)
  · exact Or.inl (hc.2 z w₁ w₂ α h₁ h₂)
  · exact Or.inr (Or.inl (hc.2 z w₁ w₃ α h₁ h₃))
  · exact Or.inr (Or.inr (hc.2 z w₂ w₃ β h₂ h₃))
  · exact Or.inr (Or.inr (hc.2 z w₂ w₃ α h₂ h₃))
  · exact Or.inr (Or.inl (hc.2 z w₁ w₃ β h₁ h₃))
  · exact Or.inl (hc.2 z w₁ w₂ β h₁ h₂)
  · exact Or.inl (hc.2 z w₁ w₂ β h₁ h₂)

private lemma kempeGraph_deg_le_one_of_free_left {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {α β : κ} {v : V} (hv : IsFree c v α) {w₁ w₂ : V}
    (h₁ : (kempeGraph c α β).Adj v w₁) (h₂ : (kempeGraph c α β).Adj v w₂) : w₁ = w₂ :=
  hc.2 v w₁ w₂ β (h₁.2.resolve_left (hv w₁)) (h₂.2.resolve_left (hv w₂))

private lemma kempeGraph_deg_le_one_of_free_right {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {α β : κ} {v : V} (hv : IsFree c v β) {w₁ w₂ : V}
    (h₁ : (kempeGraph c α β).Adj v w₁) (h₂ : (kempeGraph c α β).Adj v w₂) : w₁ = w₂ :=
  hc.2 v w₁ w₂ α (h₁.2.resolve_right (hv w₁)) (h₂.2.resolve_right (hv w₂))

/-- In a graph of maximum degree at most `2`, two paths starting at `u` and avoiding a common
neighbor `r` of `u` that end at degree-at-most-`1` vertices must share their endpoint. -/
private lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : V}
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : V} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | u, r, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq => by
    have hvr : v = r := ha v r h₂ hr
    refine False.elim (hrq ?_)
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ q'.start_mem_support)
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ => by
    have hvr : v = r := hb v r h₁ hr
    refine False.elim (hrp ?_)
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem u (hvr ▸ p'.start_mem_support)
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := by
      intro h
      apply hrp
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support)
    have hv₂r : r ≠ v₂ := by
      intro h
      apply hrq
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support)
    have hv : v₁ = v₂ := by
      rcases hdeg2 u r v₁ v₂ hr h₁ h₂ with h | h | h
      · exact False.elim (hv₁r h)
      · exact False.elim (hv₂r h)
      · exact h
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1

/-- In a graph of maximum degree at most `2`, a connected component cannot contain three pairwise
distinct vertices of degree at most `1`. -/
private lemma not_reachable_both_of_deg_le_two {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, H.Adj x w₁ → H.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ¬ H.Reachable x a ∨ ¬ H.Reachable x b := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath
  obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv : _ = _ := hx _ _ h₁ h₂
      subst hv
      exact hab (eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1)

/-- Swap the colors `α` and `β` on the connected component of `x` in `kempeGraph c α β`. -/
private noncomputable def swapKempe [DecidableEq κ] (c : Sym2 V → Option κ) (α β : κ) (x : V)
    (e : Sym2 V) : Option κ := by
  classical
  exact if ∃ u ∈ e, (kempeGraph c α β).Reachable x u then (c e).map (Equiv.swap α β) else c e

private lemma swapKempe_apply_mk [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) (α β : κ) (x v w : V) :
    swapKempe c α β x s(v, w) =
      (c s(v, w)).map (by classical exact if (kempeGraph c α β).Reachable x v then
        (Equiv.swap α β : κ → κ) else id) := by
  classical
  unfold swapKempe
  by_cases hrv : (kempeGraph c α β).Reachable x v
  · simp [hrv]
  · simp only [hrv, ↓reduceIte, Option.map_id]
    split_ifs with hex
    · cases hcvw : c s(v, w) with
      | none => rfl
      | some γ =>
        by_cases hγ : γ = α ∨ γ = β
        · exfalso
          have hadj : (kempeGraph c α β).Adj v w :=
            ⟨isValidPartial_ne hc hcvw,
              hγ.elim (fun h ↦ Or.inl (h ▸ hcvw)) (fun h ↦ Or.inr (h ▸ hcvw))⟩
          obtain ⟨u, hu, hru⟩ := hex
          exact (Sym2.mem_iff.1 hu).elim (fun h ↦ hrv (h ▸ hru))
            (fun h ↦ hrv ((h ▸ hru).trans hadj.symm.reachable))
        · push Not at hγ
          simp [Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2]
    · rfl

private lemma swapKempe_isSome [DecidableEq κ] (c : Sym2 V → Option κ) (α β : κ) (x : V)
    (e : Sym2 V) : (swapKempe c α β x e).isSome ↔ (c e).isSome := by
  unfold swapKempe
  split_ifs <;> simp

private lemma isValidPartial_swapKempe [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) (α β : κ) (x : V) :
    IsValidPartial G (swapKempe c α β x) := by
  refine ⟨fun e he ↦ hc.1 e ((swapKempe_isSome c α β x e).1 he), fun v w₁ w₂ γ h₁ h₂ ↦ ?_⟩
  rw [swapKempe_apply_mk hc] at h₁ h₂
  cases hc₁ : c s(v, w₁) with
  | none => simp [hc₁] at h₁
  | some γ₁ =>
    cases hc₂ : c s(v, w₂) with
    | none => simp [hc₂] at h₂
    | some γ₂ =>
      simp only [hc₁, hc₂, Option.map_some, Option.some.injEq] at h₁ h₂
      have hinj : Function.Injective (by classical exact if (kempeGraph c α β).Reachable x v then
          (Equiv.swap α β : κ → κ) else id) := by
        split_ifs
        · exact (Equiv.swap α β).injective
        · exact Function.injective_id
      exact hc.2 v w₁ w₂ γ₁ hc₁ ((hinj (h₁.trans h₂.symm)) ▸ hc₂)

private lemma isFree_swapKempe_of_ne [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsValidPartial G c) {α β γ : κ} (hγα : γ ≠ α) (hγβ : γ ≠ β) (x v : V)
    (hfree : IsFree c v γ) : IsFree (swapKempe c α β x) v γ := by
  intro w hw
  rw [swapKempe_apply_mk hc] at hw
  cases hcvw : c s(v, w) with
  | none => simp [hcvw] at hw
  | some δ =>
    simp only [hcvw, Option.map_some, Option.some.injEq] at hw
    split_ifs at hw
    · have hδ : δ = γ := by
        calc δ = Equiv.swap α β (Equiv.swap α β δ) := (Equiv.swap_apply_self α β δ).symm
          _ = Equiv.swap α β γ := by rw [hw]
          _ = γ := Equiv.swap_apply_of_ne_of_ne hγα hγβ
      exact hfree w (hδ ▸ hcvw)
    · exact hfree w (hw ▸ hcvw)

private lemma isFree_swapKempe_of_not_reachable [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {α β : κ} {x v : V}
    (hnot : ¬ (kempeGraph c α β).Reachable x v) {γ : κ} (hfree : IsFree c v γ) :
    IsFree (swapKempe c α β x) v γ := by
  intro w hw
  rw [swapKempe_apply_mk hc] at hw
  simp only [hnot, ↓reduceIte, Option.map_id] at hw
  exact hfree w hw

private lemma isFree_swapKempe_swap_of_reachable [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {α β : κ} {x v : V}
    (hreach : (kempeGraph c α β).Reachable x v) {γ : κ} (hfree : IsFree c v γ) :
    IsFree (swapKempe c α β x) v (Equiv.swap α β γ) := by
  intro w hw
  rw [swapKempe_apply_mk hc] at hw
  simp only [hreach, ↓reduceIte] at hw
  cases hcvw : c s(v, w) with
  | none => simp [hcvw] at hw
  | some δ =>
    simp only [hcvw, Option.map_some, Option.some.injEq] at hw
    exact hfree w ((Equiv.swap α β).injective hw ▸ hcvw)

/-- Any prefix `F.take (m + 1)` of a Vizing fan `F` with `m < F.length` is a Vizing fan. -/
private lemma isFan_take {G : SimpleGraph V} {c : Sym2 V → Option κ} {x : V} {F : List V}
    (hF : IsFan G c x F) {m : ℕ} (hm : m < F.length) :
    IsFan G c x (F.take (m + 1)) := by
  obtain ⟨hnodup, hadj, hne, h0, hstep⟩ := hF
  have hlen : (F.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  have hne' : F.take (m + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨hnodup.take, fun y hy ↦ hadj y (List.mem_of_mem_take hy), hne', ?_, ?_⟩
  · intro _
    simpa [List.getElem_take] using h0 hne
  · intro i hi
    have hi' : i + 1 < F.length := lt_of_lt_of_le (by omega) hm
    simpa [List.getElem_take] using hstep i hi'

/-- Given an uncolored edge `s(x, y₀)`, there exists a maximum-length Vizing fan at `x` starting
with `y₀`. -/
private lemma exists_max_isFan [Finite V] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none) :
    ∃ F : List V, ∃ hF : IsFan G c x F,
      F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀ ∧
      ∀ F' : List V, ∀ hF' : IsFan G c x F',
        F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = y₀ → F'.length ≤ F.length := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦
    ∃ F : List V, ∃ hF : IsFan G c x F,
      F.length = n ∧ F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀
  have hP1 : P 1 :=
    ⟨[y₀], ⟨List.nodup_singleton y₀, fun y hy ↦ by simpa [List.mem_singleton.1 hy] using hxy₀,
      List.cons_ne_nil _ _, fun _ ↦ hnone, fun i hi ↦ by simp at hi⟩, rfl, rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have h1_lt : 1 < Fintype.card V + 1 := Nat.succ_lt_succ (Fintype.card_pos_iff.2 ⟨x⟩)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1_lt, hP1⟩⟩
  obtain ⟨F, hF, hFlen, hF0⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
  refine ⟨F, hF, hF0, fun F' hF' hF'0 ↦ ?_⟩
  rw [hFlen]
  exact Finset.le_max' S F'.length (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hF'.1.length_le_card), F', hF', rfl, hF'0⟩)

/-- Kempe-chain recoloring step for a Vizing fan `F` when `α` is free at `x`, `β` is free at the
last vertex `yk` of `F`, and `s(x, F[j' + 1])` has color `β`. -/
private lemma recolor_via_kempe {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsValidPartial G c) {x : V} {F : List V} (hF : IsFan G c x F)
    {α β : κ} (hα : IsFree c x α) (hβ : IsFree c (F.getLast hF.2.2.1) β)
    {j' : ℕ} (hj : j' + 1 < F.length) (hz_col : c s(x, F[j' + 1]) = some β) :
    ∃ c' : Sym2 V → Option κ, IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF.2.2.1)) ∨ (c e).isSome := by
  classical
  have hFne : F ≠ [] := hF.2.2.1
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  have hj'_lt : j' < F.length := Nat.lt_of_succ_lt hj
  let yj := F[j']'hj'_lt
  let yk := F.getLast hFne
  have hyj_free_β : IsFree c yj β := by
    obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 j' hj
    exact (Option.some.inj (ha_col.symm.trans hz_col)) ▸ ha_free
  let c' := swapKempe c α β x
  have hc' : IsValidPartial G c' := isValidPartial_swapKempe hc α β x
  have hc'_supp : ∀ e, (c' e).isSome ↔ (c e).isSome := swapKempe_isSome c α β x
  have hxβ' : IsFree c' x β := by
    simpa [c'] using isFree_swapKempe_swap_of_reachable hc
      (SimpleGraph.Reachable.refl (G := kempeGraph c α β) (u := x)) hα
  have hc'_at_x_ne : ∀ i (hi : i < F.length), i ≠ j' + 1 → ∀ a, c s(x, F[i]) = some a →
      a ≠ α ∧ a ≠ β ∧ c' s(x, F[i]) = some a := by
    intro i hi hne a ha
    have haα : a ≠ α := fun h ↦ hα F[i] (h ▸ ha)
    have haβ : a ≠ β := fun h ↦
      hne ((List.Nodup.getElem_inj_iff hF.1).1 (hc.2 x F[i] F[j' + 1] β (h ▸ ha) hz_col))
    refine ⟨haα, haβ, ?_⟩
    rw [show c' s(x, F[i]) = _ from swapKempe_apply_mk hc α β x x F[i]]
    simp [ha, Equiv.swap_apply_of_ne_of_ne haα haβ]
  by_cases hreach : (kempeGraph c α β).Reachable x yj
  · have hyj_ne_yk : yj ≠ yk := by
      have hyk_eq : yk = F[F.length - 1]'(Nat.sub_lt hFpos Nat.one_pos) :=
        List.getLast_eq_getElem hFne
      rw [hyk_eq]
      intro heq
      have := (List.Nodup.getElem_inj_iff hF.1).1 heq
      omega
    have hnot_reach_yk : ¬ (kempeGraph c α β).Reachable x yk :=
      (not_reachable_both_of_deg_le_two (kempeGraph_deg_le_two hc α β)
        (G.ne_of_adj (hF.2.1 yj (List.getElem_mem _)))
        (G.ne_of_adj (hF.2.1 yk (List.getLast_mem _))) hyj_ne_yk
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_left hc hα)
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_right hc hyj_free_β)
        (fun _ _ ↦ kempeGraph_deg_le_one_of_free_right hc hβ)).resolve_left (not_not.2 hreach)
    have hF' : IsFan G c' x F := by
      refine ⟨hF.1, hF.2.1, hFne, ?_, ?_⟩
      · intro _
        rw [show c' s(x, F[0]'hFpos) = _ from swapKempe_apply_mk hc α β x x (F[0]'hFpos)]
        simp [hF.2.2.2.1 hFne]
      · intro i hi
        by_cases hij : i + 1 = j' + 1
        · have hi_eq : i = j' := Nat.succ.inj hij
          refine ⟨α, ?_, ?_⟩
          · rw [show c' s(x, F[i + 1]) = _ from swapKempe_apply_mk hc α β x x F[i + 1]]
            have hcol : c s(x, F[i + 1]) = some β := by
              simpa [hi_eq] using hz_col
            simp [hcol]
          · have hfi : F[i]'(Nat.lt_of_succ_lt hi) = yj := by congr 1
            simpa [c', hfi] using isFree_swapKempe_swap_of_reachable hc hreach hyj_free_β
        · obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 i hi
          obtain ⟨haα, haβ, ha_col'⟩ := hc'_at_x_ne (i + 1) hi hij a ha_col
          exact ⟨a, ha_col', isFree_swapKempe_of_ne hc haα haβ x _ ha_free⟩
    obtain ⟨c'', hc'', hsupp''⟩ := shiftFan_and_color x β F c' hFne hc' hF' hxβ'
      (isFree_swapKempe_of_not_reachable hc hnot_reach_yk hβ)
    exact ⟨c'', hc'', fun e ↦ by simpa [hc'_supp e] using hsupp'' e⟩
  · let F₁ := F.take (j' + 1)
    have hF₁_len : F₁.length = j' + 1 := List.length_take_of_le (Nat.le_of_lt hj)
    have hF₁_ne : F₁ ≠ [] := by intro h; rw [h] at hF₁_len; simp at hF₁_len
    have hF₁_0 : F₁[0]'(List.length_pos_of_ne_nil hF₁_ne) = F[0]'hFpos := by
      simp [F₁, List.getElem_take]
    have hF₁_last : F₁.getLast hF₁_ne = yj := by
      rw [List.getLast_eq_getElem]
      simp only [F₁, List.getElem_take]
      congr 1
      have hsub : (F.take (j' + 1)).length = j' + 1 := hF₁_len
      omega
    have hF₁_fan : IsFan G c' x F₁ := by
      have hF₁_orig := isFan_take hF hj'_lt
      refine ⟨hF₁_orig.1, hF₁_orig.2.1, hF₁_ne, ?_, ?_⟩
      · intro _
        have hnone₁ : c s(x, F₁[0]'(List.length_pos_of_ne_nil hF₁_ne)) = none :=
          hF₁_orig.2.2.2.1 hF₁_ne
        rw [show c' s(x, F₁[0]'(List.length_pos_of_ne_nil hF₁_ne)) = _ from
          swapKempe_apply_mk hc α β x x _]
        simp [hnone₁]
      · intro i hi
        have hi_lt : i + 1 < j' + 1 := by omega
        obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 i (lt_trans hi_lt hj)
        obtain ⟨haα, haβ, ha_col'⟩ := hc'_at_x_ne (i + 1) (lt_trans hi_lt hj) (ne_of_lt hi_lt) a
          ha_col
        exact ⟨a, by simpa [F₁, List.getElem_take] using ha_col',
          by simpa [F₁, List.getElem_take] using isFree_swapKempe_of_ne hc haα haβ x _ ha_free⟩
    have hyjβ' : IsFree c' (F₁.getLast hF₁_ne) β :=
      hF₁_last ▸ isFree_swapKempe_of_not_reachable hc hreach hyj_free_β
    obtain ⟨c'', hc'', hsupp''⟩ := shiftFan_and_color x β F₁ c' hF₁_ne hc' hF₁_fan hxβ' hyjβ'
    exact ⟨c'', hc'', fun e ↦ by simpa [hF₁_0, hc'_supp e] using hsupp'' e⟩

/-- Key Vizing extension lemma: any valid partial `(M + 1)`-edge-coloring of a finite graph with
all degrees at most `M` can be recolored to cover one additional uncolored edge `s(x, y₀)`. -/
private lemma extend_partial_coloring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M)
    {c : Sym2 V → Option (Fin (M + 1))} (hc : IsValidPartial G c)
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none) :
    ∃ c' : Sym2 V → Option (Fin (M + 1)), IsValidPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = s(x, y₀) ∨ (c e).isSome := by
  obtain ⟨F, hF, hF0, hFmax⟩ := exists_max_isFan hxy₀ hnone
  have hFne : F ≠ [] := hF.2.2.1
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  obtain ⟨α, hα⟩ := exists_isFree hdeg hc x
  obtain ⟨β, hβ⟩ := exists_isFree hdeg hc (F.getLast hFne)
  by_cases hxβ : IsFree c x β
  · obtain ⟨c', hc', hsupp⟩ := shiftFan_and_color x β F c hFne hc hF hxβ hβ
    exact ⟨c', hc', fun e ↦ by simpa [hF0] using hsupp e⟩
  · simp only [IsFree, not_forall, Classical.not_not] at hxβ
    obtain ⟨z, hz_col⟩ := hxβ
    have hz_mem : z ∈ F := by
      by_contra hz_not
      have hF' : IsFan G c x (F ++ [z]) := by
        refine ⟨List.nodup_append.2 ⟨hF.1, List.nodup_singleton z,
          fun v hv w hw ↦ by rw [List.mem_singleton.1 hw]; exact fun h ↦ hz_not (h ▸ hv)⟩,
          fun y hy ↦ ?_, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact hF.2.1 y hy
          · exact (List.mem_singleton.1 hy) ▸ isValidPartial_adj hc hz_col
        · intro _
          simpa [List.getElem_append_left hFpos] using hF.2.2.2.1 hFne
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < F.length
          · simp only [List.getElem_append_left hil,
              List.getElem_append_left (Nat.lt_of_succ_lt hil)]
            exact hF.2.2.2.2 i hil
          · have hieq : i + 1 = F.length := by omega
            have hi_lt : i < F.length := by omega
            have hlast : F[i]'hi_lt = F.getLast hFne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            refine ⟨β, ?_, ?_⟩
            · simp [hieq, hz_col]
            · simpa [List.getElem_append_left hi_lt, hlast] using hβ
      have hle := hFmax (F ++ [z]) hF' (by simpa [List.getElem_append_left hFpos] using hF0)
      simp at hle
    obtain ⟨j, hj, hFj⟩ := List.getElem_of_mem hz_mem
    have hj_ne : j ≠ 0 := by
      intro h0
      subst h0
      have hnone_z : c s(x, z) = none := hFj ▸ hF.2.2.2.1 hFne
      simp [hz_col] at hnone_z
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
    obtain ⟨c', hc', hsupp⟩ := recolor_via_kempe hc hF hα hβ hj (hFj.symm ▸ hz_col)
    exact ⟨c', hc', fun e ↦ by simpa [hF0] using hsupp e⟩

private lemma exists_total_partial_coloring [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    ∀ n : ℕ, ∀ c : Sym2 V → Option (Fin (M + 1)),
      IsValidPartial G c →
      (G.edgeFinset.filter fun e ↦ (c e).isNone).card = n →
      ∃ c' : Sym2 V → Option (Fin (M + 1)), IsValidPartial G c' ∧ ∀ e ∈ G.edgeSet, (c' e).isSome
  | 0, c, hc, hcard => by
    refine ⟨c, hc, fun e he ↦ ?_⟩
    by_contra hnot
    have hnone : (c e).isNone := by cases hce : c e <;> simp_all
    have hpos : 0 < (G.edgeFinset.filter fun e ↦ (c e).isNone).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 he, hnone⟩⟩
    omega
  | n + 1, c, hc, hcard => by
    classical
    have hpos : 0 < (G.edgeFinset.filter fun e ↦ (c e).isNone).card := by omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hpos
    obtain ⟨he₀_edge, he₀_none⟩ := Finset.mem_filter.1 he₀
    have he₀_eq_none : c e₀ = none := Option.isNone_iff_eq_none.1 he₀_none
    rcases e₀ with ⟨x, y₀⟩
    obtain ⟨c₁, hc₁, hsupp₁⟩ :=
      extend_partial_coloring hdeg hc (G.mem_edgeFinset.1 he₀_edge) he₀_eq_none
    have hfilt : (G.edgeFinset.filter fun e ↦ (c₁ e).isNone) =
        (G.edgeFinset.filter fun e ↦ (c e).isNone).erase s(x, y₀) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨he, hnone₁⟩
        have hnot_some : ¬ (c₁ e).isSome := by cases hc1e : c₁ e <;> simp_all
        rw [hsupp₁ e, not_or] at hnot_some
        exact ⟨hnot_some.1, he, by cases hce : c e <;> simp_all⟩
      · rintro ⟨hne', he, hnone⟩
        refine ⟨he, ?_⟩
        have hnot_some : ¬ (c e).isSome := by cases hce : c e <;> simp_all
        have hnot_some₁ : ¬ (c₁ e).isSome := by rw [hsupp₁ e]; tauto
        cases hc1e : c₁ e <;> simp_all
    have hcard₁ : (G.edgeFinset.filter fun e ↦ (c₁ e).isNone).card = n := by
      rw [hfilt, Finset.card_erase_of_mem he₀, hcard]; omega
    exact exists_total_partial_coloring hdeg n c₁ hc₁ hcard₁

end Helpers

variable {V : Type*}

/-- **Vizing's edge-coloring theorem (bounded-degree form).** If `G` is a finite simple graph in
which every vertex has degree at most `M`, then its line graph `G.lineGraph` is `(M + 1)`-colorable
(equivalently, `G` admits a proper `(M + 1)`-edge-coloring). -/
theorem colorable_lineGraph_add_one_of_forall_degree_le [Finite V] (G : SimpleGraph V)
    [instLF : G.LocallyFinite] (M : ℕ) (hdeg : ∀ v, G.degree v ≤ M) :
    G.lineGraph.Colorable (M + 1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hdeg' : ∀ v, @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) ≤ M := by
    intro v
    have hcard : @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) =
        @SimpleGraph.degree V G v (instLF v) := by
      rw [← @card_neighborSet_eq_degree V G v (Subtype.fintype (· ∈ G.neighborSet v)),
        ← @card_neighborSet_eq_degree V G v (instLF v)]
      exact @Fintype.card_congr _ _ (Subtype.fintype (· ∈ G.neighborSet v)) (instLF v)
        (Equiv.refl _)
    rw [hcard]
    exact hdeg v
  obtain ⟨c, hc, htot⟩ := exists_total_partial_coloring hdeg'
    (G.edgeFinset.filter fun _ ↦ (none : Option (Fin (M + 1))).isNone).card
    (fun _ ↦ none) (isValidPartial_none G) rfl
  let lab : G.EdgeLabeling (Fin (M + 1)) := fun e ↦ (c e.1).get (htot e.1 e.2)
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  refine ⟨lab, ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hc₁ : c s(v, w₁) = some (lab ⟨s(v, w₁), h₁⟩) := (Option.some_get _).symm
  have hc₂ : c s(v, w₂) = some (lab ⟨s(v, w₂), h₂⟩) := (Option.some_get _).symm
  exact hc.2 v w₁ w₂ _ hc₁ (hcol ▸ hc₂)

/-- **Vizing's edge-coloring theorem.** The line graph of any finite simple graph `G` is
`(G.maxDegree + 1)`-colorable. -/
theorem colorable_lineGraph_maxDegree_add_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.lineGraph.Colorable (G.maxDegree + 1) :=
  G.colorable_lineGraph_add_one_of_forall_degree_le G.maxDegree G.degree_le_maxDegree

/-- **Vizing's upper bound on the chromatic index.** For any finite simple graph `G`,
`G.lineGraph.chromaticNumber ≤ G.maxDegree + 1`. -/
theorem chromaticNumber_lineGraph_le_maxDegree_add_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.lineGraph.chromaticNumber ≤ G.maxDegree + 1 := by
  simpa using G.colorable_lineGraph_maxDegree_add_one.chromaticNumber_le

/-- **Vizing's theorem (two-sided chromatic-index inequality).** For every finite simple graph `G`,
`G.maxDegree ≤ G.lineGraph.chromaticNumber ≤ G.maxDegree + 1`. -/
theorem maxDegree_le_and_chromaticNumber_lineGraph_le (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ G.lineGraph.chromaticNumber ∧
      G.lineGraph.chromaticNumber ≤ G.maxDegree + 1 :=
  ⟨G.maxDegree_le_chromaticNumber_lineGraph, G.chromaticNumber_lineGraph_le_maxDegree_add_one⟩

/-- Bounded-degree chromatic-index upper bound for any finite simple graph `[Finite V]` without
requiring a computable `Fintype` or `DecidableRel` instance. -/
theorem chromaticNumber_lineGraph_le_add_one_of_forall_degree_le [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    G.lineGraph.chromaticNumber ≤ M + 1 := by
  simpa using (G.colorable_lineGraph_add_one_of_forall_degree_le M hdeg).chromaticNumber_le

/-- Two-sided Vizing inequality for any finite simple graph `[Finite V]` with vertex degrees bounded
by `M`. -/
theorem degree_le_and_chromaticNumber_lineGraph_le_of_finite [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] {M : ℕ} (hdeg : ∀ v, G.degree v ≤ M) :
    (∀ v, (G.degree v : ℕ∞) ≤ G.lineGraph.chromaticNumber) ∧
      G.lineGraph.chromaticNumber ≤ M + 1 :=
  ⟨fun v ↦ G.degree_le_chromaticNumber_lineGraph v,
    G.chromaticNumber_lineGraph_le_add_one_of_forall_degree_le hdeg⟩

end VizingProof

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- An explicit proper `3`-edge-coloring of the complete graph `K_3` sending `s(i, j)` to
`-(i + j)` in `Fin 3`. -/
def topFinThreeEdgeColoring : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun i j _ ↦ -(i + j)) fun i j _ ↦ by rw [add_comm]

/-- Evaluation of `topFinThreeEdgeColoring` on any edge `s(i, j)` of `K_3`. -/
@[simp, grind =]
theorem topFinThreeEdgeColoring_get (i j : Fin 3) (h : (⊤ : SimpleGraph (Fin 3)).Adj i j) :
    topFinThreeEdgeColoring.get i j h = -(i + j) :=
  rfl

/-- `topFinThreeEdgeColoring` is a proper `3`-edge-coloring of `K_3`, witnessing non-vacuity of
`SimpleGraph.IsProperEdgeColoring` on a nontrivial graph. -/
theorem isProperEdgeColoring_topFinThree :
    (⊤ : SimpleGraph (Fin 3)).IsProperEdgeColoring topFinThreeEdgeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  exact add_left_cancel (neg_injective (show -(v + w₁) = -(v + w₂) from hcol))

/-- The uniform `0`-edge-labeling of `K_3` is not a proper edge coloring, witnessing
non-tautology of `SimpleGraph.IsProperEdgeColoring` on a nontrivial graph. -/
theorem not_isProperEdgeColoring_const_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsProperEdgeColoring
        (EdgeLabeling.mk (fun _ _ _ ↦ (0 : Fin 3)) fun _ _ _ ↦ rfl) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro h
  exact (by decide : (1 : Fin 3) ≠ 2) (h 0 1 2 (by decide) (by decide) rfl)

/-- The line graph of `K_3` is not `2`-colorable. -/
theorem not_colorable_lineGraph_top_fin_three_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).lineGraph.Colorable 2 := by
  intro hc
  let e : Fin 3 → (⊤ : SimpleGraph (Fin 3)).edgeSet
    | 0 => ⟨s(1, 2), by decide⟩
    | 1 => ⟨s(0, 2), by decide⟩
    | 2 => ⟨s(0, 1), by decide⟩
  have hpair : Pairwise fun i j : Fin 3 ↦ (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj (e i) (e j) := by
    intro i j hij
    have hne : e i ≠ e j := fun heq ↦ by
      have hval : (e i : Sym2 (Fin 3)) = (e j : Sym2 (Fin 3)) := congrArg Subtype.val heq
      fin_cases i <;> fin_cases j <;> simp [e] at hval hij
    refine lineGraph_adj_iff_exists.2 ⟨hne, -(i + j), ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact by decide
  have hle := hc.card_le_of_pairwise_adj e hpair
  simp at hle

/-- The complete graph `K_2` has chromatic index `1 = Δ(K_2)`. -/
theorem chromaticNumber_lineGraph_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).lineGraph.chromaticNumber = 1 := by
  apply le_antisymm
  · have hsub : Subsingleton (⊤ : SimpleGraph (Fin 2)).edgeSet := by
      refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      simp only [mem_edgeSet, top_adj] at he₁ he₂
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [Sym2.eq_swap]
    exact chromaticNumber_le_one_of_subsingleton _
  · simpa using maxDegree_le_chromaticNumber_lineGraph (⊤ : SimpleGraph (Fin 2))

/-- The complete graph `K_3` has chromatic index `3 = Δ(K_3) + 1`, showing that Vizing's upper
bound `Δ(G) + 1` is sharp. -/
theorem chromaticNumber_lineGraph_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber = 3 := by
  have hle : (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber ≤ 3 :=
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.2
      ⟨topFinThreeEdgeColoring, isProperEdgeColoring_topFinThree⟩).chromaticNumber_le
  have hgt : ¬ (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber ≤ 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, chromaticNumber_le_iff_colorable]
    exact not_colorable_lineGraph_top_fin_three_two
  refine le_antisymm hle ?_
  rcases lt_or_ge (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber 3 with hlt | hge
  · exact False.elim (hgt (Order.le_of_lt_add_one hlt))
  · exact hge

/-- An explicit proper `3`-edge-coloring (1-factorization) of the complete graph `K_4`. -/
def topFinFourEdgeColoring : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk
    (fun i j _ ↦
      if i = 3 then ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
      else if j = 3 then ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      else ⟨(3 - (i.val + j.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- Evaluation of `topFinFourEdgeColoring` on any edge `s(i, j)` of `K_4`. -/
@[simp, grind =]
theorem topFinFourEdgeColoring_get (i j : Fin 4) (h : (⊤ : SimpleGraph (Fin 4)).Adj i j) :
    topFinFourEdgeColoring.get i j h =
      if i = 3 then ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
      else if j = 3 then ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      else ⟨(3 - (i.val + j.val) % 3) % 3, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- `topFinFourEdgeColoring` is a proper `3`-edge-coloring of `K_4`. -/
theorem isProperEdgeColoring_topFinFour :
    (⊤ : SimpleGraph (Fin 4)).IsProperEdgeColoring topFinFourEdgeColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  simp only [top_adj] at h₁ h₂
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
    simp_all [topFinFourEdgeColoring, EdgeLabeling.mk]

/-- The complete graph `K_4` has chromatic index `3 = Δ(K_4)`, witnessing a class-1 complete graph
achieving the lower bound `Δ(G)`. -/
theorem chromaticNumber_lineGraph_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.chromaticNumber = 3 := by
  apply le_antisymm
  · exact (colorable_lineGraph_iff_exists_isProperEdgeColoring.2
      ⟨topFinFourEdgeColoring, isProperEdgeColoring_topFinFour⟩).chromaticNumber_le
  · simpa using maxDegree_le_chromaticNumber_lineGraph (⊤ : SimpleGraph (Fin 4))

end Witnesses

end SimpleGraph
