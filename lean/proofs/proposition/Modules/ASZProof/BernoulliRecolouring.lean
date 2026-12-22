import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BernoulliRecolouring

variable {κ : Type*} [Fintype κ]

noncomputable def measure (p : unitInterval) : Measure (κ → Bool) :=
  Measure.pi fun _ : κ => bernoulliMeasure true false p

instance (p : unitInterval) : IsProbabilityMeasure (measure p : Measure (κ → Bool)) := by
  unfold measure
  infer_instance

theorem independent (p : unitInterval) :
    iIndepFun (fun (i : κ) (ω : κ → Bool) => ω i) (measure p) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

theorem coordinate (p : unitInterval) (i : κ) (b : Bool) :
    (measure p).real {ω | ω i = b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  have he := measurePreserving_eval (fun _ : κ => bernoulliMeasure true false p) i
  have h := he.measure_preimage (MeasurableSet.singleton b).nullMeasurableSet
  change (measure p) {ω | ω i = b} = _ at h
  rw [Measure.real, h]
  change (bernoulliMeasure true false p).real {b} = _
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (MeasurableSet.singleton false)
      (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (MeasurableSet.singleton true)
      (by simp) (by simp)

theorem maskProbability (p : unitInterval) (S : Finset κ) (sel : κ → Bool) :
    (measure p).real {ω | ∀ i ∈ S, ω i = sel i} =
      ∏ i ∈ S, if sel i then (p : ℝ) else 1 - (p : ℝ) := by
  have hprod := (independent p).measure_inter_preimage_eq_mul S
    (sets := fun i => {sel i}) (fun i _ => MeasurableSet.singleton (sel i))
  have hset :
      (⋂ i ∈ S, (fun ω : κ → Bool => ω i) ⁻¹' {sel i}) =
      {ω | ∀ i ∈ S, ω i = sel i} := by
    ext ω
    simp
  rw [hset] at hprod
  rw [Measure.real, hprod, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => coordinate p i (sel i)

theorem maskProbabilitySplit (p : unitInterval) (S : Finset κ) (sel : κ → Bool) :
    (measure p).real {ω | ∀ i ∈ S, ω i = sel i} =
      (p : ℝ) ^ (S.filter fun i => sel i = true).card *
        (1 - (p : ℝ)) ^ (S.filter fun i => sel i ≠ true).card := by
  classical
  rw [maskProbability, ← Finset.prod_filter_mul_prod_filter_not (p := fun i => sel i = true)]
  congr 1
  · calc
      _ = ∏ _ ∈ S.filter (fun i => sel i = true), (p : ℝ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.prod_const _
  · calc
      _ = ∏ _ ∈ S.filter (fun i => sel i ≠ true), (1 - (p : ℝ)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.prod_const _

theorem allMarked (p : unitInterval) (S : Finset κ) :
    (measure p).real {ω | ∀ i ∈ S, ω i = true} = (p : ℝ) ^ S.card := by
  rw [maskProbability p S (fun _ => true)]
  simp

theorem noMarked (p : unitInterval) (S : Finset κ) :
    (measure p).real {ω | ∀ i ∈ S, ω i = false} ≤ Real.exp (-(p : ℝ) * (S.card : ℝ)) := by
  rw [maskProbability p S (fun _ => false)]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const]
  have hnonneg : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hbase : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    linarith [Real.add_one_le_exp (-(p : ℝ))]
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hnonneg hbase _

theorem maskAtMost (p : unitInterval) (S : Finset κ) (sel : κ → Bool) (k : ℕ)
    (hk : (S.filter fun i => sel i = true).card = k) :
    (measure p).real {ω | ∀ i ∈ S, ω i = sel i} ≤ (p : ℝ) ^ k := by
  rw [maskProbabilitySplit, hk]
  have hbase : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hbase' : 1 - (p : ℝ) ≤ 1 := by linarith [p.property.1]
  have hpow := pow_le_one₀ hbase hbase' (n := (S.filter fun i => sel i ≠ true).card)
  exact mul_le_of_le_one_right (pow_nonneg p.property.1 _) hpow

theorem twoMasksAtMost (p : unitInterval) (S : Finset κ) (a b : κ → Bool) (k : ℕ)
    (ha : (S.filter fun i => a i = true).card = k)
    (hb : (S.filter fun i => b i = true).card = k) :
    (measure p).real ({ω | ∀ i ∈ S, ω i = a i} ∪ {ω | ∀ i ∈ S, ω i = b i}) ≤
      2 * (p : ℝ) ^ k := by
  exact (measureReal_union_le _ _).trans (by linarith [maskAtMost p S a k ha, maskAtMost p S b k hb])

end BernoulliRecolouring
