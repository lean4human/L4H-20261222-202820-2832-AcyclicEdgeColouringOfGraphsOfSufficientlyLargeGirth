import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace FiniteLocalLemma

variable {ι : Type*} [DecidableEq ι]

private theorem avoidanceChain (q : Finset ι → ℝ) (r : ι → Finset ι → ℝ)
    (w : ι → ℝ) (R U T : Finset ι) (hdis : Disjoint U T) (hsub : U ∪ T ⊆ R)
    (hw : ∀ i, w i < 1)
    (hstep : ∀ S i, S ⊂ R → i ∉ S → r i S ≤ w i * q S)
    (hrec : ∀ S i, i ∉ S → q (insert i S) = q S - r i S) :
    q U * (∏ i ∈ T, (1 - w i)) ≤ q (U ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      have hiU : i ∉ U := fun hm => Finset.disjoint_left.mp hdis hm (Finset.mem_insert_self i T)
      have hdis' : Disjoint U T :=
        hdis.mono_right (Finset.subset_insert i T)
      have hsub' : U ∪ T ⊆ R :=
        (Finset.union_subset_union_right (Finset.subset_insert i T)).trans hsub
      have hi' : i ∉ U ∪ T := by simp [hi, hiU]
      have hiR : i ∈ R := hsub (Finset.mem_union_right U (Finset.mem_insert_self i T))
      have hlt : U ∪ T ⊂ R := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub', fun h => hi' (h ▸ hiR)⟩
      have hnext := hstep (U ∪ T) i hlt hi'
      have hins : U ∪ insert i T = insert i (U ∪ T) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [Finset.prod_insert hi, hins, hrec _ _ hi']
      calc
        q U * ((1 - w i) * ∏ j ∈ T, (1 - w j))
            = (q U * ∏ j ∈ T, (1 - w j)) * (1 - w i) := by ring
        _ ≤ q (U ∪ T) * (1 - w i) :=
          mul_le_mul_of_nonneg_right (ih hdis' hsub') (by linarith [hw i])
        _ ≤ q (U ∪ T) - r i (U ∪ T) := by nlinarith

/-- The finite local lemma in terms of joint avoidance mass `q S` and the mass `r i S`
of event `i` occurring while every event in `S` is avoided. -/
theorem asymmetric (q : Finset ι → ℝ) (r : ι → Finset ι → ℝ)
    (p w : ι → ℝ) (D : ι → Finset ι)
    (hzero : q ∅ = 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (hrec : ∀ S i, i ∉ S → q (insert i S) = q S - r i S)
    (hmono : ∀ i S T, S ⊆ T → r i T ≤ r i S)
    (hind : ∀ i S, i ∉ S → Disjoint S (D i) → r i S = p i * q S)
    (hprob : ∀ i, p i ≤ w i * ∏ j ∈ D i, (1 - w j))
    (S : Finset ι) : 0 < q S := by
  have both (S : Finset ι) : 0 < q S ∧ ∀ i ∉ S, r i S ≤ w i * q S := by
    induction S using Finset.strongInduction with
    | H S ih =>
      have hpos : 0 < q S := by
        by_cases hempty : S = ∅
        · simp [hempty, hzero]
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hj' : j ∉ S.erase j := Finset.notMem_erase j S
        obtain ⟨hp, hcond⟩ := ih (S.erase j) (Finset.erase_ssubset hj)
        have hpr : 0 < (1 - w j) * q (S.erase j) := mul_pos (by linarith [hw j]) hp
        have hb := hcond j hj'
        rw [← Finset.insert_erase hj, hrec _ _ hj']
        nlinarith
      refine ⟨hpos, ?_⟩
      intro i hi
      let U := S \ D i
      let T := S ∩ D i
      have hdis : Disjoint U T := by
        rw [Finset.disjoint_left]
        intro j hU hT
        exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_inter.mp hT).2
      have hcover : U ∪ T = S := by
        ext j
        by_cases hj : j ∈ D i <;> simp [U, T, hj]
      have hU : U ⊆ S := Finset.sdiff_subset
      have hT : T ⊆ D i := Finset.inter_subset_right
      have hposU : 0 < q U := by
        by_cases hUS : U = S
        · simpa [hUS] using hpos
        exact (ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hU, hUS⟩)).1
      have hUpper := avoidanceChain q r w S U T hdis hcover.le (fun j => (hw j).2)
        (fun R j hR hj => (ih R hR).2 j hj) hrec
      rw [hcover] at hUpper
      have hprod : (∏ j ∈ D i, (1 - w j)) ≤ ∏ j ∈ T, (1 - w j) := by
        apply Finset.prod_le_prod_of_subset_of_le_one₀ hT
        · intro j _
          linarith [hw j]
        · intro j _ _
          linarith [hw j]
      have hInd : r i U = p i * q U :=
        hind i U (fun h => hi (hU h)) (by
          rw [Finset.disjoint_left]
          intro j hjU hjD
          exact (Finset.mem_sdiff.mp hjU).2 hjD)
      calc
        r i S ≤ r i U := hmono i U S hU
        _ = p i * q U := hInd
        _ ≤ (w i * ∏ j ∈ D i, (1 - w j)) * q U :=
          mul_le_mul_of_nonneg_right (hprob i) hposU.le
        _ ≤ (w i * ∏ j ∈ T, (1 - w j)) * q U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hw i).1) hposU.le
        _ = w i * (q U * ∏ j ∈ T, (1 - w j)) := by ring
        _ ≤ w i * q S := mul_le_mul_of_nonneg_left hUpper (hw i).1
  exact (both S).1

open Set MeasureTheory ProbabilityTheory

/-- The set of outcomes that avoid every event in the index set. -/
def avoids {Ω : Type*} (A : ι → Set Ω) (S : Finset ι) : Set Ω :=
  {ω | ∀ i ∈ S, ω ∉ A i}

theorem measurableAvoids {Ω : Type*} [MeasurableSpace Ω] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (S : Finset ι) : MeasurableSet (avoids A S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avoids]
  | @insert i S hi ih =>
    have h : avoids A (insert i S) = avoids A S \ A i := by
      ext ω
      simp [avoids, forall_and, or_imp, and_comm]
    rw [h]
    exact ih.diff (hA i)

theorem exists_avoiding {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ι → Set Ω) (w : ι → ℝ)
    (D : ι → Finset ι) (hA : ∀ i, MeasurableSet (A i))
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (hind : ∀ i S, i ∉ S → Disjoint S (D i) → IndepSet (A i) (avoids A S) μ)
    (hprob : ∀ i, μ.real (A i) ≤ w i * ∏ j ∈ D i, (1 - w j))
    (S : Finset ι) : ∃ ω, ∀ i ∈ S, ω ∉ A i := by
  let q := fun T => μ.real (avoids A T)
  let r := fun i T => μ.real (A i ∩ avoids A T)
  have qzero : q ∅ = 1 := by simp [q, avoids]
  have hrec : ∀ T i, i ∉ T → q (insert i T) = q T - r i T := by
    intro T i _
    have h : avoids A (insert i T) = avoids A T \ (A i ∩ avoids A T) := by
      ext ω
      simp only [avoids, mem_ofPred_eq, Finset.mem_insert, or_imp, forall_and, forall_eq,
        mem_sdiff, mem_inter_iff]
      tauto
    apply (congrArg μ.real h).trans
    exact measureReal_sdiff inter_subset_right ((hA i).inter (measurableAvoids hA T))
  have mono : ∀ i T U, T ⊆ U → r i U ≤ r i T := by
    intro i T U h
    exact measureReal_mono fun ω hω => ⟨hω.1, fun j hj => hω.2 j (h hj)⟩
  have indEq : ∀ i T, i ∉ T → Disjoint T (D i) → r i T = μ.real (A i) * q T := by
    intro i T hi hd
    change (μ (A i ∩ avoids A T)).toReal = _
    rw [(hind i T hi hd).measure_inter_eq_mul, ENNReal.toReal_mul]
    rfl
  have hpos := asymmetric q r (fun i => μ.real (A i)) w D qzero hw hrec mono indEq hprob S
  by_contra! hn
  have he : avoids A S = ∅ := by
    ext ω
    simp [avoids, hn ω]
  simp [q, he] at hpos

omit [DecidableEq ι] in
/-- The joint avoidance condition depends only on the union of the coordinate supports.
Disjointness from that union gives exactly the independence hypothesis of the local lemma. -/
theorem indepAvoidsOfSupports {Ω κ : Type*} [DecidableEq κ]
    [MeasurableSpace Ω] {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : ∀ k, Ω → β k) (hf : ∀ k, Measurable (f k)) (hi : iIndepFun f μ)
    (E : ι → Finset κ) (C : ∀ i, Set (∀ k : E i, β k))
    (hC : ∀ i, MeasurableSet (C i)) (i : ι) (S : Finset ι)
    (hdis : ∀ j ∈ S, Disjoint (E i) (E j)) :
    IndepSet ((fun ω (k : E i) => f k ω) ⁻¹' C i)
      (avoids (fun j => (fun ω (k : E j) => f k ω) ⁻¹' C j) S) μ := by
  let U := S.biUnion E
  have hU : Disjoint (E i) U := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp hk'
    exact Finset.disjoint_left.mp (hdis j hj) hk hj'
  let restrict (j : S) (x : ∀ k : U, β k) (k : E (j : ι)) : β k :=
    x ⟨k, Finset.mem_biUnion.mpr ⟨j, j.property, k.property⟩⟩
  let B : Set (∀ k : U, β k) := ⋂ j : S, (restrict j ⁻¹' C j)ᶜ
  have hB : MeasurableSet B := by
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.compl
    apply (hC j).preimage
    exact Measurable.of_eval fun _ => measurable_pi_apply _
  have havoids :
      avoids (fun j => (fun ω (k : E j) => f k ω) ⁻¹' C j) S =
      (fun ω (k : U) => f k ω) ⁻¹' B := by
    ext ω
    simp only [avoids, mem_ofPred_eq, mem_preimage, B, mem_iInter, mem_compl_iff, restrict]
    exact ⟨fun h j => h j j.property, fun h j hj => h ⟨j, hj⟩⟩
  rw [havoids]
  have hfE : Measurable (fun ω (k : E i) => f k ω) := Measurable.of_eval fun k => hf k
  have hfU : Measurable (fun ω (k : U) => f k ω) := Measurable.of_eval fun k => hf k
  exact (indepFun_iff_indepSet_preimage hfE hfU).mp
    (hi.indepFun_finset (E i) U hU hf) _ _ (hC i) hB

end FiniteLocalLemma
