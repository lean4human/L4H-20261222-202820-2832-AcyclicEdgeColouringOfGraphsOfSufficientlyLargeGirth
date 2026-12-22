import ASZProof.BernoulliRecolouring
import ASZProof.FiniteLocalLemma
import ASZProof.LLLConstants

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace RecolouringProbability

variable {κ : Type*} [Fintype κ]

noncomputable def markRate (d : ℝ) (hd : 2 ≤ d) : unitInterval :=
  ⟨1 / (32 * d), by
    have hd₀ : 0 < d := by linarith
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩

theorem pairInequality {d : ℝ} (hd : 2 ≤ d) (E : Finset κ) (hE : E.card = 2) :
    (BernoulliRecolouring.measure (markRate d hd)).real {ω | ∀ e ∈ E, ω e = true} <
      (1 / (512 * d ^ 2)) * Real.exp (-((E.card : ℝ) / (48 * d))) := by
  rw [BernoulliRecolouring.allMarked, hE]
  change (1 / (32 * d)) ^ 2 < _
  rw [show (1 / (32 * d)) ^ 2 = 1 / (1024 * d ^ 2) by ring]
  exact AcyclicRecolouring.incidentPair hd

theorem survivalInequality {d : ℝ} (hd : 2 ≤ d) (E : Finset κ)
    (hg : 2000 * d * Real.log d ≤ (E.card : ℝ)) :
    (BernoulliRecolouring.measure (markRate d hd)).real {ω | ∀ e ∈ E, ω e = false} <
      (1 / (128 * d ^ 2)) * Real.exp (-((E.card : ℝ) / (48 * d))) := by
  refine (BernoulliRecolouring.noMarked (markRate d hd) E).trans_lt ?_
  have heq : -((markRate d hd : unitInterval) : ℝ) * (E.card : ℝ) =
      -((E.card : ℝ) / (32 * d)) := by
    change -(1 / (32 * d)) * (E.card : ℝ) = _
    ring
  rw [heq]
  exact AcyclicRecolouring.survivingCycle hd hg

theorem alternateInequality {d : ℝ} (hd : 2 ≤ d) (E : Finset κ) (a b : κ → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hE : E.card = 2 * k)
    (ha : (E.filter fun e => a e = true).card = k)
    (hb : (E.filter fun e => b e = true).card = k) :
    (BernoulliRecolouring.measure (markRate d hd)).real ({ω | ∀ e ∈ E, ω e = a e} ∪ {ω | ∀ e ∈ E, ω e = b e}) <
      (1 / (2 * d) ^ k) * Real.exp (-((E.card : ℝ) / (48 * d))) := by
  refine (BernoulliRecolouring.twoMasksAtMost (markRate d hd) E a b k ha hb).trans_lt ?_
  rw [hE]
  change 2 * (1 / (32 * d)) ^ k < _
  rw [div_pow, one_pow, ← div_eq_mul_one_div, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  exact AcyclicRecolouring.alternatingCycle hd k hk

theorem singleAlternateInequality {d : ℝ} (hd : 2 ≤ d) (E : Finset κ) (a : κ → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hE : E.card = 2 * k)
    (ha : (E.filter fun e => a e = true).card = k) :
    (BernoulliRecolouring.measure (markRate d hd)).real {ω | ∀ e ∈ E, ω e = a e} <
      (1 / (2 * d) ^ k) * Real.exp (-((E.card : ℝ) / (48 * d))) := by
  simpa only [union_self] using alternateInequality hd E a a k hk hE ha ha

/-- The remaining graph-specific inputs are the finite masked event family, its probability
estimates, and the sum of weights of all events incident with each coordinate. -/
theorem existsSelection {ι : Type*} [Fintype ι] [DecidableEq κ] {d : ℝ} (hd : 2 ≤ d)
    (E : ι → Finset κ) (A : ∀ i, Set (E i → Bool))
    (hA : ∀ i, MeasurableSet (A i)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 4)
    (hweight : ∀ e : κ, ∑ i ∈ Finset.univ.filter (fun i => e ∈ E i), w i ≤ 1 / (64 * d))
    (hmass : ∀ i, (BernoulliRecolouring.measure (markRate d hd)).real ((fun (ω : κ → Bool) (e : E i) => ω e) ⁻¹' A i) ≤
      w i * Real.exp (-((E i).card / (48 * d)))) :
    ∃ ω : κ → Bool, ∀ i, (fun e : E i => ω e) ∉ A i := by
  classical
  let p := markRate d hd
  let B := fun i => (fun ω : κ → Bool => fun e : E i => ω e) ⁻¹' A i
  let D := fun i => Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (E i) (E j)
  have hB (i : ι) : MeasurableSet (B i) :=
    (hA i).preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hind (i : ι) (S : Finset ι) (hi : i ∉ S) (hD : Disjoint S (D i)) :
      IndepSet (B i) (FiniteLocalLemma.avoids B S) (BernoulliRecolouring.measure p) := by
    refine FiniteLocalLemma.indepAvoidsOfSupports (fun e (ω : κ → Bool) => ω e)
      (fun _ => measurable_pi_apply _) (BernoulliRecolouring.independent p) E A hA i S ?_
    intro j hj
    by_contra hn
    have hdj : j ∈ D i := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi (h ▸ hj), hn⟩
    exact Finset.disjoint_left.mp hD hj hdj
  have hprob (i : ι) : (BernoulliRecolouring.measure p).real (B i) ≤ w i * ∏ j ∈ D i, (1 - w j) := by
    apply (hmass i).trans
    refine mul_le_mul_of_nonneg_left (AcyclicRecolouring.edgeDependencyProduct
      (D i) (E i) (fun j e => e ∈ E j) w (fun j _ => hw j) ?_ ?_) (hw i).1
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2.2
      by_contra hf
      push Not at hf
      exact h (Finset.disjoint_left.mpr hf)
    · intro e _
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (hw j).1)).trans (hweight e)
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  obtain ⟨ω, hω⟩ := FiniteLocalLemma.exists_avoiding (BernoulliRecolouring.measure p) B w D hB
    (fun j => ⟨(hw j).1, by linarith [(hw j).2]⟩) hind hprob Finset.univ
  exact ⟨ω, fun i => hω i (Finset.mem_univ _)⟩

theorem existsSelectionOfCounts {ι : Type*} [Fintype ι] [DecidableEq κ] {d : ℝ}
    (hd : 2 ≤ d) (E : ι → Finset κ) (A : ∀ i, Set (E i → Bool))
    (hA : ∀ i, MeasurableSet (A i)) (kind : ι → AcyclicRecolouring.Kind)
    (hpair : ∀ e : κ,
        (((Finset.univ.filter fun i => e ∈ E i).filter
          fun i => kind i = .pair).card : ℝ) ≤ 2 * d)
    (hsurvive : ∀ e : κ,
        (((Finset.univ.filter fun i => e ∈ E i).filter
          fun i => kind i = .surviving).card : ℝ) ≤ d)
    (halternate : ∀ (e : κ) (n : ℕ),
        (((Finset.univ.filter fun i => e ∈ E i).filter
          fun i => kind i = .alternating n).card : ℝ) ≤ 2 * d ^ (10 + n - 1))
    (hmass : ∀ i, (BernoulliRecolouring.measure (markRate d hd)).real ((fun (ω : κ → Bool) (e : E i) => ω e) ⁻¹' A i) ≤
      AcyclicRecolouring.eventWeight d (kind i) * Real.exp (-((E i).card / (48 * d)))) :
    ∃ ω : κ → Bool, ∀ i, (fun e : E i => ω e) ∉ A i :=
  existsSelection hd E A hA (AcyclicRecolouring.eventWeight d ∘ kind)
    (fun i => AcyclicRecolouring.eventWeightBound hd (kind i))
    (fun e => AcyclicRecolouring.edgeBudgetOfCounts hd _ kind (hpair e) (hsurvive e) (halternate e))
    hmass

end RecolouringProbability
