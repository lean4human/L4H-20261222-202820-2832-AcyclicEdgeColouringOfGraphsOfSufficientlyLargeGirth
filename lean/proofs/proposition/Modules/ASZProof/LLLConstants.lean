import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace AcyclicRecolouring

private theorem slack {d : ℝ} (hd : 2 ≤ d) :
    Real.exp (-(1 / (48 * d))) ≤ 1 - 1 / (64 * d) := by
  have hd₀ : 0 < d := by linarith
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hbase : 0 ≤ 1 - 1 / (64 * d) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (48 * d))) hbase
  calc
    1 ≤ (1 - 1 / (64 * d)) * (1 / (48 * d) + 1) := by
      field_simp
      nlinarith
    _ ≤ (1 - 1 / (64 * d)) * Real.exp (1 / (48 * d)) := he

theorem dependencySlack {d : ℝ} (hd : 2 ≤ d) (n : ℕ) :
    Real.exp (-(n / (48 * d))) ≤ (1 - 1 / (64 * d)) ^ n := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-(1 / (48 * d)))).le (slack hd) n
  rw [← Real.exp_nat_mul] at h
  convert h using 2
  ring

theorem incidentPair {d : ℝ} (hd : 2 ≤ d) :
    1 / (1024 * d ^ 2) < (1 / (512 * d ^ 2)) * Real.exp (-(2 / (48 * d))) := by
  have hd₀ : 0 < d := by linarith
  have hexp : (1 / 2 : ℝ) < Real.exp (-(2 / (48 * d))) := by
    have hexp := Real.add_one_le_exp (-(2 / (48 * d)))
    have hh : 2 / (48 * d) < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  calc
    1 / (1024 * d ^ 2) = (1 / (512 * d ^ 2)) * (1 / 2) := by ring
    _ < _ := mul_lt_mul_of_pos_left hexp (by positivity)

theorem survivingCycle {d x : ℝ} (hd : 2 ≤ d)
    (hx : 2000 * d * Real.log d ≤ x) :
    Real.exp (-(x / (32 * d))) <
      (1 / (128 * d ^ 2)) * Real.exp (-(x / (48 * d))) := by
  have hd₀ : 0 < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have htwo : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogs : Real.log (128 * d ^ 2) ≤ 9 * Real.log d := by
    rw [Real.log_mul (by norm_num) (by positivity), h128, Real.log_pow]
    push_cast
    linarith
  have hstrict : Real.log (128 * d ^ 2) < x / (96 * d) := by
    rw [lt_div_iff₀ (by positivity)]
    have hx' : 9 * Real.log d * (96 * d) < 2000 * d * Real.log d := by
      nlinarith [mul_pos hd₀ hlog]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlogs (by positivity)) (hx'.trans_le hx)
  rw [one_div, ← Real.exp_log (show 0 < 128 * d ^ 2 by positivity), ← Real.exp_neg, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  have hsplit : x / (32 * d) = x / (96 * d) + x / (48 * d) := by ring
  linarith

theorem alternatingCycle {d : ℝ} (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    2 / (32 * d) ^ k <
      (1 / (2 * d) ^ k) * Real.exp (-(2 * (k : ℝ) / (48 * d))) := by
  have hd₀ : 0 < d := by linarith
  have h : (1 / 2 : ℝ) < Real.exp (-(2 / (48 * d))) := by
    have hexp := Real.add_one_le_exp (-(2 / (48 * d)))
    have hh : 2 / (48 * d) < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hp : (2 : ℝ) ≤ 8 ^ k := by
    calc
      (2 : ℝ) ≤ 8 ^ (1 : ℕ) := by norm_num
      _ ≤ 8 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hconst : (32 * d) = (2 * d) * 16 := by ring
  have hstrict : (1 / 2 : ℝ) ^ k < Real.exp (-(2 / (48 * d))) ^ k :=
    pow_lt_pow_left₀ h (by norm_num) (by omega)
  have hstart : 2 / (16 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      2 * (2 : ℝ) ^ k ≤ 8 ^ k * 2 ^ k := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = 1 * 16 ^ k := by rw [← mul_pow]; norm_num
  have hmain := mul_lt_mul_of_pos_left (hstart.trans_lt hstrict)
    (show 0 < 1 / (2 * d) ^ k by positivity)
  rw [← Real.exp_nat_mul] at hmain
  have hleft : 2 / (32 * d) ^ k = (1 / (2 * d) ^ k) * (2 / (16 : ℝ) ^ k) := by
    rw [hconst, mul_pow]
    ring
  rw [hleft]
  convert hmain using 3
  ring

private theorem factorBudget {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 4) :
    Real.exp (-(4 / 3 * w)) ≤ 1 - w := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hbase : 0 ≤ 1 - w := by linarith
  calc
    1 ≤ (1 - w) * (4 / 3 * w + 1) := by
      nlinarith [mul_nonneg hw (sub_nonneg.mpr hw')]
    _ ≤ (1 - w) * Real.exp (4 / 3 * w) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hbase

open scoped BigOperators

theorem dependencyProduct {α : Type*} (S : Finset α) (w : α → ℝ) (B : ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ 1 / 4) (hB : ∑ a ∈ S, w a ≤ B) :
    Real.exp (-(4 / 3 * B)) ≤ ∏ a ∈ S, (1 - w a) := by
  classical
  calc
    Real.exp (-(4 / 3 * B)) ≤ Real.exp (-(4 / 3 * ∑ a ∈ S, w a)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := ?_
  clear hB B
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hWa := hw a (Finset.mem_insert_self a S)
      have hParts := ih fun b hb => hw b (Finset.mem_insert_of_mem hb)
      have hreorder : -(4 / 3 * (w a + ∑ b ∈ S, w b)) =
          -(4 / 3 * w a) + -(4 / 3 * ∑ b ∈ S, w b) := by ring
      rw [Finset.sum_insert ha, hreorder, Real.exp_add, Finset.prod_insert ha]
      exact mul_le_mul (factorBudget hWa.1 hWa.2) hParts (Real.exp_pos _).le
        (by linarith [hWa.2])

theorem chargeToEdges {α β : Type*} (S : Finset α) (X : Finset β)
    (touches : α → β → Prop) [DecidableRel touches]
    (w : α → ℝ) (B : ℝ) (hw : ∀ a ∈ S, 0 ≤ w a)
    (cover : ∀ a ∈ S, ∃ e ∈ X, touches a e)
    (perEdge : ∀ e ∈ X, ∑ a ∈ S.filter (touches · e), w a ≤ B) :
    ∑ a ∈ S, w a ≤ (X.card : ℝ) * B := by
  calc
    ∑ a ∈ S, w a ≤ ∑ a ∈ S, ∑ e ∈ X, if touches a e then w a else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨e, he, htouch⟩ := cover a ha
      have hterm : (if touches a e then w a else 0) = w a := by simp [htouch]
      have hsum := Finset.single_le_sum
        (f := fun i => if touches a i then w a else 0)
        (fun i _ => by split <;> simp [hw a ha]) he
      simpa only [hterm] using hsum
    _ = ∑ e ∈ X, ∑ a ∈ S.filter (touches · e), w a := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ (X.card : ℝ) * B := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum perEdge

theorem edgeDependencyProduct {α β : Type*} {d : ℝ}
    (S : Finset α) (X : Finset β) (touches : α → β → Prop) [DecidableRel touches]
    (w : α → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ 1 / 4)
    (cover : ∀ a ∈ S, ∃ e ∈ X, touches a e)
    (perEdge : ∀ e ∈ X, ∑ a ∈ S.filter (touches · e), w a ≤ 1 / (64 * d)) :
    Real.exp (-((X.card : ℝ) / (48 * d))) ≤ ∏ a ∈ S, (1 - w a) := by
  have hc := chargeToEdges S X touches w _ (fun a ha => (hw a ha).1) cover perEdge
  convert dependencyProduct S w _ hw hc using 2
  ring

theorem minimumAlternatingHalfLength {d : ℝ} (hd : 2 ≤ d) (k : ℕ)
    (hg : 2000 * d * Real.log d ≤ 2 * (k : ℝ)) : 10 ≤ k := by
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have hl := h₂.trans (Real.log_le_log (by norm_num) hd)
  have hk : (10 : ℝ) ≤ k := by nlinarith [mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr hl)]
  exact_mod_cast hk

theorem alternatingBudget {d : ℝ} (hd : 2 ≤ d) (K : Finset ℕ) :
    ∑ n ∈ K, (2 * d ^ (10 + n - 1)) * (1 / (2 * d) ^ (10 + n)) ≤
      1 / (256 * d) := by
  have hd₀ : 0 < d := by linarith
  have hform (n : ℕ) : (2 * d ^ (10 + n - 1)) * (1 / (2 * d) ^ (10 + n)) =
      (1 / (512 * d)) * ((1 : ℝ) / 2) ^ n := by
    have heq : 10 + n = (10 + n - 1) + 1 := by omega
    conv_lhs =>
      rw [mul_pow, pow_add, show (2 : ℝ) ^ 10 = 1024 by norm_num]
      rw [show d ^ (10 + n) = d ^ (10 + n - 1) * d by rw [← pow_succ, ← heq]]
    rw [div_pow, one_pow]
    field_simp
    ring
  calc
    ∑ n ∈ K, (2 * d ^ (10 + n - 1)) * (1 / (2 * d) ^ (10 + n))
      = (1 / (512 * d)) * ∑ n ∈ K, ((1 : ℝ) / 2) ^ n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => hform n
    _ ≤ (1 / (512 * d)) * 2 := by
      have hs := summable_geometric_two.sum_le_tsum K (fun n _ => by positivity)
      rw [hasSum_geometric_two.tsum_eq] at hs
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 / (256 * d) := by ring

theorem combinedEdgeBudget {d a b c : ℝ}
    (ha : a ≤ 1 / (256 * d)) (hb : b ≤ 1 / (128 * d)) (hc : c ≤ 1 / (256 * d)) :
    a + b + c ≤ 1 / (64 * d) := by
  calc
    a + b + c ≤ 1 / (256 * d) + 1 / (128 * d) + 1 / (256 * d) := by linarith
    _ = 1 / (64 * d) := by ring

inductive Kind
  | pair
  | surviving
  | alternating (excess : ℕ)
  deriving DecidableEq

noncomputable def eventWeight (d : ℝ) : Kind → ℝ
  | .pair => 1 / (512 * d ^ 2)
  | .surviving => 1 / (128 * d ^ 2)
  | .alternating n => 1 / (2 * d) ^ (10 + n)

theorem eventWeightBound {d : ℝ} (hd : 2 ≤ d) (e : Kind) :
    0 ≤ eventWeight d e ∧ eventWeight d e ≤ 1 / 4 := by
  have hd₀ : 0 < d := by linarith
  cases e with
  | pair =>
    dsimp [eventWeight]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith
  | surviving =>
    dsimp [eventWeight]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith
  | alternating n =>
    dsimp [eventWeight]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have h₄ : (4 : ℝ) ≤ (2 * d) ^ (10 + n) := calc
      (4 : ℝ) ≤ (2 * d) ^ (1 : ℕ) := by simp; linarith
      _ ≤ (2 * d) ^ (10 + n) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith

theorem edgeBudgetOfCounts {ι : Type*} {d : ℝ} (hd : 2 ≤ d)
    (S : Finset ι) (kind : ι → Kind)
    (hp : ((S.filter fun i => kind i = .pair).card : ℝ) ≤ 2 * d)
    (hs : ((S.filter fun i => kind i = .surviving).card : ℝ) ≤ d)
    (ha : ∀ n, ((S.filter fun i => kind i = .alternating n).card : ℝ) ≤
      2 * d ^ (10 + n - 1)) :
    ∑ i ∈ S, eventWeight d (kind i) ≤ 1 / (64 * d) := by
  classical
  have hd₀ : 0 < d := by linarith
  let excess : Kind → ℕ
    | .alternating n => n
    | _ => 0
  let K := S.image (excess ∘ kind)
  let f : ℕ ↪ Kind := ⟨Kind.alternating, fun _ _ h => Kind.alternating.inj h⟩
  let C := insert Kind.pair (insert Kind.surviving (K.map f))
  have hcover (i : ι) (hi : i ∈ S) : kind i ∈ C := by
    cases hki : kind i with
    | pair => simp [C]
    | surviving => simp [C]
    | alternating n =>
      have hn : n ∈ K := Finset.mem_image.mpr ⟨i, hi, by simp [excess, hki]⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨n, hn, rfl⟩))
  let load := fun e => ∑ i ∈ S.filter (fun i => kind i = e), eventWeight d (kind i)
  have ht (e : Kind) : load e = ((S.filter fun i => kind i = e).card : ℝ) * eventWeight d e := by
    dsimp [load]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hp' : load .pair ≤ 1 / (256 * d) := by
    rw [ht]
    have hm := mul_le_mul_of_nonneg_right hp (eventWeightBound hd .pair).1
    refine hm.trans_eq ?_
    change 2 * d * (1 / (512 * d ^ 2)) = _
    field_simp
    norm_num
  have hs' : load .surviving ≤ 1 / (128 * d) := by
    rw [ht]
    have hm := mul_le_mul_of_nonneg_right hs (eventWeightBound hd .surviving).1
    refine hm.trans_eq ?_
    change d * (1 / (128 * d ^ 2)) = _
    field_simp
  have ha' : ∑ n ∈ K, load (.alternating n) ≤ 1 / (256 * d) := by
    refine (Finset.sum_le_sum (g := fun n => (2 * d ^ (10 + n - 1)) * (1 / (2 * d) ^ (10 + n)))
      (fun n _ => ?_)).trans ?_
    · rw [ht]
      simpa only [eventWeight] using
        mul_le_mul_of_nonneg_right (ha n) (eventWeightBound hd (.alternating n)).1
    · exact alternatingBudget hd K
  have hpC : Kind.pair ∉ insert Kind.surviving (K.map f) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · cases h
    obtain ⟨n, _, hn⟩ := Finset.mem_map.mp h
    change Kind.alternating n = Kind.pair at hn
    cases hn
  have hsC : Kind.surviving ∉ K.map f := by
    intro h
    obtain ⟨n, _, hn⟩ := Finset.mem_map.mp h
    change Kind.alternating n = Kind.surviving at hn
    cases hn
  have hfib := Finset.sum_fiberwise_of_maps_to hcover fun i => eventWeight d (kind i)
  change ∑ e ∈ C, load e = _ at hfib
  rw [← hfib]
  dsimp [C]
  rw [Finset.sum_insert hpC, Finset.sum_insert hsC, Finset.sum_map, ← add_assoc]
  exact combinedEdgeBudget hp' hs' ha'

end AcyclicRecolouring
