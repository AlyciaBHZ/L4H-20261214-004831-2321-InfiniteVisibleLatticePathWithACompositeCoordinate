import Erdos1212Kernel.Part013
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.RiemannZeta

/- Erdos1212Kernel.TaoVdcBandRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVdcBareFirst (k : Nat) (N T : Real) : Real :=
  (1 / N ^ (taoVdcAlpha k)) * (N ^ k / T) ^ (taoVdcBeta k)

theorem taoVdc_pow_half_gap {k : Nat} (hk : 2 ≤ k) : 2 ^ (k - 1) + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hindex : n + 1 - 1 = n := by omega
      rw [hindex, pow_succ]
      have hp : 2 ≤ 2 ^ n := by
        have : 1 ≤ n := by omega
        exact (pow_le_pow_right₀ (by norm_num) this : 2 ^ 1 ≤ 2 ^ n)
      omega

theorem taoVdc_double_beta_le_alpha {k : Nat} (hk : 2 ≤ k) :
    2 * taoVdcBeta k ≤ taoVdcAlpha k := by
  have hpowNat := taoVdc_pow_half_gap hk
  have hpow : (2 : Real) ^ (k - 1) + 2 ≤ 2 ^ k := by exact_mod_cast hpowNat
  have hkm : k - 1 = (k - 2) + 1 := by omega
  rw [hkm, pow_succ] at hpow
  have hden : 0 < (2 : Real) ^ k - 2 := by
    have hp : 0 < (2 : Real) ^ (k - 2) * 2 := by positivity
    linarith
  have hpowpos : 0 < (2 : Real) ^ (k - 2) := by positivity
  unfold taoVdcBeta taoVdcAlpha
  rw [show 2 * (1 / ((2 : Real) ^ k - 2)) = 2 / ((2 : Real) ^ k - 2) by ring]
  apply (div_le_div_iff₀ hden hpowpos).2
  nlinarith

theorem taoVdc_band_ratio_le (k : Nat) {N T : Real} (hk : 2 ≤ k)
    (hN : 1 ≤ N) (hT : 0 < T) (hlow : N ^ (k - 1) ≤ T) :
    taoVdcBareFirst k N T ≤ taoVdcSecond k N T := by
  have hNp : 0 < N := by linarith
  have hb := taoVdcBeta_pos hk
  have hba := taoVdc_double_beta_le_alpha hk
  have hindex : k = (k - 1) + 1 := by omega
  have hratio : N ^ k / T ≤ N := by
    apply (div_le_iff₀ hT).2
    rw [hindex, pow_succ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlow hNp.le
  have hq : 1 / N ≤ T / N ^ k := by
    apply (div_le_div_iff₀ hNp (pow_pos hNp k)).2
    rw [one_mul, hindex, pow_succ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlow hNp.le
  have hratioPow := Real.rpow_le_rpow (by positivity) hratio hb.le
  have hqPow := Real.rpow_le_rpow (by positivity) hq hb.le
  have hexp : taoVdcBeta k - taoVdcAlpha k ≤ -taoVdcBeta k := by linarith
  have hNexp := Real.rpow_le_rpow_of_exponent_le hN hexp
  unfold taoVdcBareFirst taoVdcSecond
  calc
    _ = N ^ (-taoVdcAlpha k) * (N ^ k / T) ^ (taoVdcBeta k) := by
      rw [one_div, Real.rpow_neg hNp.le]
    _ ≤ N ^ (-taoVdcAlpha k) * N ^ (taoVdcBeta k) :=
      mul_le_mul_of_nonneg_left hratioPow (Real.rpow_nonneg hNp.le _)
    _ = N ^ (taoVdcBeta k - taoVdcAlpha k) := by
      rw [← Real.rpow_add hNp]
      congr 1
      ring
    _ ≤ N ^ (-taoVdcBeta k) := hNexp
    _ = (1 / N) ^ (taoVdcBeta k) := by
      rw [Real.div_rpow (by norm_num : (0 : Real) ≤ 1) hNp.le, Real.one_rpow,
        one_div, Real.rpow_neg hNp.le]
    _ ≤ (T / N ^ k) ^ (taoVdcBeta k) := hqPow

theorem taoVdc_log_power_le_four_log (k : Nat) {T : Real} (hT : 0 ≤ T) :
    (Real.log (2 + T)) ^ (taoVdcAlpha k) + 1 ≤ 4 * Real.log (2 + T) := by
  have hL : (1 : Real) / 2 ≤ Real.log (2 + T) := taoSecondDerivative_log_lower hT
  by_cases hL1 : Real.log (2 + T) ≤ 1
  · have hp := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hL1 (taoVdcAlpha_pos k).le
    rw [Real.one_rpow] at hp
    linarith
  · have hLone : 1 ≤ Real.log (2 + T) := (lt_of_not_ge hL1).le
    have hp := Real.rpow_le_rpow_of_exponent_le hLone (taoVdcAlpha_le_one k)
    rw [Real.rpow_one] at hp
    linarith

theorem taoVdcRate_band_bound (k : Nat) {N T : Real} (hk : 2 ≤ k)
    (hN : 1 ≤ N) (hT : 0 < T) (hlow : N ^ (k - 1) ≤ T) :
    taoVdcRate k N T ≤ 4 * Real.log (2 + T) * taoVdcSecond k N T := by
  have hbare := taoVdc_band_ratio_le k hk hN hT hlow
  have hLnonneg : 0 ≤ Real.log (2 + T) ^ (taoVdcAlpha k) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hSnonneg : 0 ≤ taoVdcSecond k N T := by
    unfold taoVdcSecond
    positivity
  have hfirst : taoVdcFirst k N T ≤ taoVdcSecond k N T *
      Real.log (2 + T) ^ (taoVdcAlpha k) := by
    unfold taoVdcFirst taoVdcBareFirst at *
    exact mul_le_mul_of_nonneg_right hbare hLnonneg
  rw [taoVdcRate_split]
  calc
    _ ≤ taoVdcSecond k N T * Real.log (2 + T) ^ (taoVdcAlpha k) +
        taoVdcSecond k N T := add_le_add hfirst le_rfl
    _ = taoVdcSecond k N T *
        (Real.log (2 + T) ^ (taoVdcAlpha k) + 1) := by ring
    _ ≤ taoVdcSecond k N T * (4 * Real.log (2 + T)) :=
      mul_le_mul_of_nonneg_left (taoVdc_log_power_le_four_log k hT.le) hSnonneg
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLogDirichletShort -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoLogDerivativeHypotheses_short (t : Real) (k N M : Nat) (hN : 0 < N) (hMN : M ≤ N) :
    taoDerivativeHypotheses (taoLogDerivativeFamily t) k (N : Real) ((N : Real) + M)
      (taoLogDerivativeAmplitude k) N (taoLogFrequency t) := by
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  apply taoDerivativeHypotheses_restrict (taoLogDerivativeHypotheses t k hNp)
  intro x hx
  constructor
  · exact hx.1
  · have hMR : (M : Real) ≤ N := by exact_mod_cast hMN
    nlinarith [hx.2, hMR]

theorem taoLogDirichlet_short_vdc_bound (t : Real) (k N M : Nat)
    (hk : 2 ≤ k) (hN : 0 < N) (hMN : M ≤ N) (ht : t ≠ 0) :
    ‖∑ n ∈ taoCorputInterval (N : Int) M,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      256 * (taoLogDerivativeAmplitude k) ^ (2 * taoVdcAlpha k) *
        taoVdcRate k N (taoLogFrequency t) := by
  have hA := taoLogDerivativeAmplitude_one_le k
  have hT := taoLogFrequency_pos ht
  have hF := taoLogDerivativeHypotheses_short t k N M hN hMN
  have h := taoVdc_proposition10 (taoLogDerivativeFamily t) k (N : Int) M N
    hk hA hN hT hMN hF
  have hsum : (∑ n ∈ taoCorputInterval (N : Int) M,
      taoCorputPhase (taoLogDerivativeFamily t 0 (n : Real))) =
      ∑ n ∈ taoCorputInterval (N : Int) M,
        (n : Complex) ^ (-(t : Complex) * Complex.I) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnleft := (Finset.mem_Ico.mp hn).1
    have hnpos : (0 : Real) < (n : Real) := by
      exact_mod_cast (show (0 : Int) < n by omega)
    rw [taoLogDerivativeFamily_zero]
    exact taoCorputLogPhase_cpow t hnpos
  rw [hsum] at h
  simpa only [taoVdcRate] using h

theorem taoLogDirichlet_short_band_bound (t : Real) (k N M : Nat)
    (hk : 2 ≤ k) (hN : 0 < N) (hMN : M ≤ N) (ht : t ≠ 0)
    (hlow : (N : Real) ^ (k - 1) ≤ taoLogFrequency t) :
    ‖∑ n ∈ taoCorputInterval (N : Int) M,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k) := by
  have hNp : 1 ≤ (N : Real) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hT := taoLogFrequency_pos ht
  have hbase := taoLogDirichlet_short_vdc_bound t k N M hk hN hMN ht
  have hamp := taoLogDerivativeAmplitude_uniform hk
  have hrate := taoVdcRate_band_bound k hk hNp hT hlow
  have hright : 0 ≤ 256 * (2 : Real) ^ 32 := by positivity
  calc
    _ ≤ 256 * taoLogDerivativeAmplitude k ^ (2 * taoVdcAlpha k) *
        taoVdcRate k N (taoLogFrequency t) := hbase
    _ ≤ 256 * (2 : Real) ^ 32 *
        (4 * Real.log (2 + taoLogFrequency t) * taoVdcSecond k N (taoLogFrequency t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hamp (by norm_num : (0 : Real) ≤ 256)) hrate
        (taoVdcRate_pos k (by linarith) hT).le hright
    _ = (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k) := by
      unfold taoVdcSecond
      norm_num
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoWeightedPrefixAbel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoPrefixSum (z : Nat → Complex) (m : Nat) : Complex := ∑ n ∈ Finset.range m, z n

theorem taoPrefixSum_zero (z : Nat → Complex) : taoPrefixSum z 0 = 0 := by simp [taoPrefixSum]

theorem taoPrefixSum_succ (z : Nat → Complex) (m : Nat) :
    taoPrefixSum z (m + 1) - taoPrefixSum z m = z m := by
  simp only [taoPrefixSum, Finset.sum_range_succ]
  ring

theorem taoWeightedPrefix_telescope (w : Nat → Real) (m : Nat) :
    w m + ∑ n ∈ Finset.range m, (w n - w (n + 1)) = w 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith

/-- Exact finite Abel identity with prefix sums, retaining the final
prefix and every weight difference. -/
theorem taoWeightedPrefix_abel_identity (z : Nat → Complex) (w : Nat → Real) (m : Nat) :
    (∑ n ∈ Finset.range (m + 1), (w n : Complex) * z n) =
      (w m : Complex) * taoPrefixSum z (m + 1) +
        ∑ n ∈ Finset.range m, ((w n - w (n + 1) : Real) : Complex) * taoPrefixSum z (n + 1) := by
  have h := taoFirstDerivative_abel_identity (taoPrefixSum z) (fun n => (w n : Complex)) m
  simp only [taoPrefixSum_succ, taoPrefixSum_zero, zero_mul, sub_zero] at h
  calc
    _ = ∑ n ∈ Finset.range (m + 1), z n * (w n : Complex) := by
      apply Finset.sum_congr rfl
      intro n _hn
      ring
    _ = taoPrefixSum z (m + 1) * (w m : Complex) +
        ∑ n ∈ Finset.range m, taoPrefixSum z (n + 1) * ((w n : Complex) - (w (n + 1) : Complex)) := h
    _ = _ := by
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro n _hn
        push_cast
        ring

/-- A nonnegative decreasing real weight costs only its initial value
against a uniform bound for all literal prefixes. -/
theorem taoWeightedPrefix_norm_bound (z : Nat → Complex) (w : Nat → Real) (M : Nat) {B : Real}
    (hB : 0 ≤ B) (hw0 : ∀ n ≤ M, 0 ≤ w n)
    (hmono : ∀ n, n + 1 < M → w (n + 1) ≤ w n)
    (hprefix : ∀ m ≤ M, ‖taoPrefixSum z m‖ ≤ B) :
    ‖∑ n ∈ Finset.range M, (w n : Complex) * z n‖ ≤ B * w 0 := by
  cases M with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
      exact mul_nonneg hB (hw0 0 le_rfl)
  | succ m =>
      rw [taoWeightedPrefix_abel_identity]
      have hwm : 0 ≤ w m := hw0 m (by omega)
      have hend : ‖(w m : Complex) * taoPrefixSum z (m + 1)‖ ≤ B * w m := by
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwm]
        nlinarith [hprefix (m + 1) le_rfl]
      have hdiff (n : Nat) (hn : n ∈ Finset.range m) : 0 ≤ w n - w (n + 1) := by
        exact sub_nonneg.mpr (hmono n (by have := Finset.mem_range.mp hn; omega))
      have hsum : ‖∑ n ∈ Finset.range m,
          ((w n - w (n + 1) : Real) : Complex) * taoPrefixSum z (n + 1)‖ ≤
          B * ∑ n ∈ Finset.range m, (w n - w (n + 1)) := by
        calc
          _ ≤ ∑ n ∈ Finset.range m,
              ‖((w n - w (n + 1) : Real) : Complex) * taoPrefixSum z (n + 1)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range m, B * (w n - w (n + 1)) := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff n hn)]
            have hp := hprefix (n + 1) (by have := Finset.mem_range.mp hn; omega)
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp (hdiff n hn)
          _ = _ := by rw [Finset.mul_sum]
      have hnorm := norm_add_le ((w m : Complex) * taoPrefixSum z (m + 1))
        (∑ n ∈ Finset.range m,
          ((w n - w (n + 1) : Real) : Complex) * taoPrefixSum z (n + 1))
      have htel := taoWeightedPrefix_telescope w m
      nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDyadicWeightedDirichlet -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoDyadicWeight (N : Nat) (σ : Real) (m : Nat) : Real :=
  ((N : Real) / (N + m : Nat)) ^ σ

theorem taoDyadicWeight_nonneg (N : Nat) (σ : Real) (m : Nat) : 0 ≤ taoDyadicWeight N σ m := by
  unfold taoDyadicWeight
  exact Real.rpow_nonneg (by positivity) _

theorem taoDyadicWeight_zero {N : Nat} (hN : 0 < N) (σ : Real) : taoDyadicWeight N σ 0 = 1 := by
  unfold taoDyadicWeight
  rw [Nat.add_zero, div_self (by exact_mod_cast (Nat.ne_of_gt hN)), Real.one_rpow]

theorem taoDyadicWeight_antitone {N : Nat} (hN : 0 < N) {σ : Real} (hσ : 0 ≤ σ) (m : Nat) :
    taoDyadicWeight N σ (m + 1) ≤ taoDyadicWeight N σ m := by
  have hNR : 0 ≤ (N : Real) := by positivity
  have hd0 : 0 < ((N + m : Nat) : Real) := by positivity
  have hd1 : 0 < ((N + (m + 1) : Nat) : Real) := by positivity
  have hden : ((N + m : Nat) : Real) ≤ (N + (m + 1) : Nat) := by exact_mod_cast (by omega : N + m ≤ N + (m + 1))
  have hdiv : (N : Real) / (N + (m + 1) : Nat) ≤ (N : Real) / (N + m : Nat) :=
    div_le_div_of_nonneg_left hNR hd0 hden
  exact Real.rpow_le_rpow (by positivity) hdiv hσ

theorem taoCorputInterval_sum_eq_range {E : Type*} [AddCommMonoid E] (g : Int → E)
    (a : Int) (M : Nat) :
    (∑ n ∈ taoCorputInterval a M, g n) = ∑ m ∈ Finset.range M, g (a + m) := by
  unfold taoCorputInterval
  rw [Int.Ico_eq_finset_map, show (a + (M : Int) - a).toNat = M by omega, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro m _hm
  simp

/-- The weighted dyadic block is controlled by the same optimized bound
for every literal short prefix. This is the finite partial-summation
consumer used in the zeta reduction. -/
theorem taoDyadicWeightedDirichlet_band_bound (t σ : Real) (k N M : Nat)
    (hk : 2 ≤ k) (hN : 0 < N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hlow : (N : Real) ^ (k - 1) ≤ taoLogFrequency t) :
    ‖∑ m ∈ Finset.range M, (taoDyadicWeight N σ m : Complex) *
        (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))‖ ≤
      (N : Real) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k)) := by
  let z : Nat → Complex := fun m =>
    (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))
  let w : Nat → Real := taoDyadicWeight N σ
  let B : Real := (N : Real) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
    (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k))
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hT := taoLogFrequency_pos ht
  have hB : 0 ≤ B := by
    unfold B
    have hlog : 0 ≤ Real.log (2 + taoLogFrequency t) := Real.log_nonneg (by linarith)
    positivity
  have hprefix (m : Nat) (hm : m ≤ M) : ‖taoPrefixSum z m‖ ≤ B := by
    have hmN := hm.trans hMN
    have h := taoLogDirichlet_short_band_bound t k N m hk hN hmN ht hlow
    have hsum : taoPrefixSum z m =
        ∑ n ∈ taoCorputInterval (N : Int) m,
          (n : Complex) ^ (-(t : Complex) * Complex.I) := by
      unfold taoPrefixSum z
      rw [taoCorputInterval_sum_eq_range]
      apply Finset.sum_congr rfl
      intro i _hi
      norm_cast
    rw [hsum]
    unfold B
    simpa only [mul_comm] using (div_le_iff₀ hNp).mp h
  have hweighted := taoWeightedPrefix_norm_bound z w M hB
    (fun n _hn => taoDyadicWeight_nonneg N σ n)
    (fun n _hn => taoDyadicWeight_antitone hN hσ n) hprefix
  rw [show w 0 = 1 by exact taoDyadicWeight_zero hN σ, mul_one] at hweighted
  exact hweighted

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDyadicComplexPower -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoDyadicWeight_scale_identity {N n : Real} (hN : 0 < N) (hn : 0 < n) (σ : Real) :
    N ^ (-σ) * (N / n) ^ σ = n ^ (-σ) := by
  rw [Real.div_rpow hN.le hn.le, Real.rpow_neg hN.le, Real.rpow_neg hn.le]
  field_simp [Real.rpow_pos_of_pos hN σ, Real.rpow_pos_of_pos hn σ]

theorem taoDyadicWeight_complex_term (N n : Nat) (hN : 0 < N) (hn : 0 < n) (hNn : N ≤ n) (σ t : Real) :
    (((N : Real) ^ (-σ) : Real) : Complex) *
        ((taoDyadicWeight N σ (n - N) : Real) : Complex) *
        ((n : Complex) ^ (-(t : Complex) * Complex.I)) =
      (n : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)) := by
  have hNR : 0 < (N : Real) := by exact_mod_cast hN
  have hnR : 0 < (n : Real) := by exact_mod_cast hn
  have hnC : (n : Complex) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hw : taoDyadicWeight N σ (n - N) = ((N : Real) / n) ^ σ := by
    unfold taoDyadicWeight
    rw [Nat.add_sub_of_le hNn]
  have hreal := taoDyadicWeight_scale_identity hNR hnR σ
  rw [hw]
  have hcast : (((N : Real) ^ (-σ) : Real) : Complex) *
      ((((N : Real) / n) ^ σ : Real) : Complex) =
      (((n : Real) ^ (-σ) : Real) : Complex) := by exact_mod_cast hreal
  rw [hcast, Complex.ofReal_cpow hnR.le]
  change (n : Complex) ^ ((-σ : Real) : Complex) *
      (n : Complex) ^ (-(t : Complex) * Complex.I) = _
  rw [show -((σ : Complex) + (t : Complex) * Complex.I) =
    ((-σ : Real) : Complex) + (-(t : Complex) * Complex.I) by push_cast; ring,
    Complex.cpow_add _ _ hnC]

theorem taoDyadicComplexPower_sum_identity (N M : Nat) (hN : 0 < N) (σ t : Real) :
    (((N : Real) ^ (-σ) : Real) : Complex) *
        (∑ m ∈ Finset.range M, (taoDyadicWeight N σ m : Complex) *
          (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))) =
      ∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _hm
  rw [← mul_assoc]
  have hn : 0 < N + m := by omega
  simpa only [Nat.add_sub_cancel_left] using
    taoDyadicWeight_complex_term N (N + m) hN hn (by omega) σ t

theorem taoDyadicComplexPower_band_bound (t σ : Real) (k N M : Nat)
    (hk : 2 ≤ k) (hN : 0 < N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hlow : (N : Real) ^ (k - 1) ≤ taoLogFrequency t) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (N : Real) ^ (1 - σ) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k)) := by
  have hNR : 0 < (N : Real) := by exact_mod_cast hN
  have hweighted := taoDyadicWeightedDirichlet_band_bound t σ k N M hk hN hMN ht hσ hlow
  have hscale : 0 ≤ (N : Real) ^ (-σ) := Real.rpow_nonneg hNR.le _
  have hmul := mul_le_mul_of_nonneg_left hweighted hscale
  have hid := taoDyadicComplexPower_sum_identity N M hN σ t
  have hscaleN : (N : Real) ^ (-σ) * (N : Real) = (N : Real) ^ (1 - σ) := by
    calc
      _ = (N : Real) ^ (-σ) * (N : Real) ^ (1 : Real) := by rw [Real.rpow_one]
      _ = (N : Real) ^ (-σ + 1) := by rw [Real.rpow_add hNR]
      _ = _ := by congr 1; ring
  have heq : (N : Real) ^ (-σ) * ((N : Real) *
      ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k))) =
      (N : Real) ^ (1 - σ) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ k) ^ (taoVdcBeta k)) := by
    rw [← mul_assoc, hscaleN]
  rw [← hid, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hscale]
  exact hmul.trans_eq heq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFrequencyOrder -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoFrequencyOrder_exists (N : Nat) (T : Real) (hN : 2 ≤ N) :
    ∃ k : Nat, T ≤ (N : Real) ^ k := by
  obtain ⟨m, hm⟩ := exists_nat_gt T
  have hm2 : (m : Real) ≤ (2 : Real) ^ m := by exact_mod_cast taoLog_nat_le_two_pow m
  have h2N : (2 : Real) ≤ N := by exact_mod_cast hN
  have hpow : (2 : Real) ^ m ≤ (N : Real) ^ m := pow_le_pow_left₀ (by norm_num) h2N m
  exact ⟨m, hm.le.trans (hm2.trans hpow)⟩

def taoFrequencyOrder (N : Nat) (T : Real) (hN : 2 ≤ N) : Nat :=
  max 2 (Nat.find (taoFrequencyOrder_exists N T hN))

theorem taoFrequencyOrder_two_le (N : Nat) (T : Real) (hN : 2 ≤ N) :
    2 ≤ taoFrequencyOrder N T hN := by
  unfold taoFrequencyOrder
  exact Nat.le_max_left _ _

theorem taoFrequencyOrder_upper (N : Nat) (T : Real) (hN : 2 ≤ N) :
    T ≤ (N : Real) ^ (taoFrequencyOrder N T hN) := by
  let hex := taoFrequencyOrder_exists N T hN
  have hspec := Nat.find_spec hex
  have hindex : Nat.find hex ≤ taoFrequencyOrder N T hN := by
    unfold taoFrequencyOrder
    exact Nat.le_max_right _ _
  have hN1 : 1 ≤ N := by omega
  have hNR : 1 ≤ (N : Real) := by exact_mod_cast hN1
  exact hspec.trans (pow_le_pow_right₀ hNR hindex)

theorem taoFrequencyOrder_lower (N : Nat) (T : Real) (hN : 2 ≤ N)
    (hNT : (N : Real) ≤ T) :
    (N : Real) ^ (taoFrequencyOrder N T hN - 1) ≤ T := by
  let hex := taoFrequencyOrder_exists N T hN
  let f := Nat.find hex
  change (N : Real) ^ (max 2 f - 1) ≤ T
  by_cases hf : f ≤ 2
  · rw [max_eq_left hf]
    norm_num
    exact hNT
  · have h2f : 2 ≤ f := by omega
    rw [max_eq_right h2f]
    have hpred : f - 1 < f := by omega
    have hnot := Nat.find_min hex hpred
    exact (lt_of_not_ge hnot).le

theorem taoFrequencyOrder_band (N : Nat) (T : Real) (hN : 2 ≤ N)
    (hNT : (N : Real) ≤ T) :
    (N : Real) ^ (taoFrequencyOrder N T hN - 1) ≤ T ∧
      T ≤ (N : Real) ^ (taoFrequencyOrder N T hN) :=
  ⟨taoFrequencyOrder_lower N T hN hNT, taoFrequencyOrder_upper N T hN⟩

/-- The order is now selected internally from the actual dyadic scale
and logarithmic frequency. -/
theorem taoDyadicComplexPower_selected_order_bound (t σ : Real) (N M : Nat)
    (hN : 2 ≤ N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hNT : (N : Real) ≤ taoLogFrequency t) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (N : Real) ^ (1 - σ) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (taoLogFrequency t / (N : Real) ^ (taoFrequencyOrder N (taoLogFrequency t) hN)) ^
          (taoVdcBeta (taoFrequencyOrder N (taoLogFrequency t) hN))) := by
  let k := taoFrequencyOrder N (taoLogFrequency t) hN
  have hk := taoFrequencyOrder_two_le N (taoLogFrequency t) hN
  have hNpos : 0 < N := by omega
  have hlow := taoFrequencyOrder_lower N (taoLogFrequency t) hN hNT
  exact taoDyadicComplexPower_band_bound t σ k N M hk hNpos hMN ht hσ hlow

theorem taoFrequencyOrder_selected_ratio_le_one (t : Real) (N : Nat)
    (hN : 2 ≤ N) (ht : t ≠ 0) :
    (taoLogFrequency t / (N : Real) ^ (taoFrequencyOrder N (taoLogFrequency t) hN)) ^
        (taoVdcBeta (taoFrequencyOrder N (taoLogFrequency t) hN)) ≤ 1 := by
  have hT := taoLogFrequency_pos ht
  have hupper := taoFrequencyOrder_upper N (taoLogFrequency t) hN
  have hden : 0 < (N : Real) ^ (taoFrequencyOrder N (taoLogFrequency t) hN) := by positivity
  have hratio : taoLogFrequency t /
      (N : Real) ^ (taoFrequencyOrder N (taoLogFrequency t) hN) ≤ 1 :=
    (div_le_one hden).2 hupper
  have hb := taoVdcBeta_pos (taoFrequencyOrder_two_le N (taoLogFrequency t) hN)
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hratio hb.le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcCrossOrderAlgebra -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVdcThreshold (k : Nat) : Real := (k : Real) - 2 + taoVdcAlpha k

theorem taoVdc_two_pow_decompose {k : Nat} (hk : 2 ≤ k) :
    (2 : Real) ^ k = 4 * (2 : Real) ^ (k - 2) := by
  rw [show k = (k - 2) + 2 by omega, pow_add]
  norm_num
  ring

theorem taoVdc_two_pow_pred {k : Nat} (hk : 2 ≤ k) :
    (2 : Real) ^ (k - 1) = 2 * (2 : Real) ^ (k - 2) := by
  rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  ring

theorem taoVdc_high_exponent_identity {k : Nat} (hk : 2 ≤ k) :
    (taoVdcAlpha k - 2) * (2 * taoVdcBeta k) = -taoVdcAlpha k := by
  have hp := taoVdc_two_pow_decompose hk
  have ha : 0 < (2 : Real) ^ (k - 2) := by positivity
  have ha1 : 1 ≤ (2 : Real) ^ (k - 2) := one_le_pow₀ (by norm_num)
  have hd : 0 < (2 : Real) ^ k - 2 := by
    rw [hp]
    nlinarith
  unfold taoVdcAlpha taoVdcBeta
  field_simp
  nlinarith

theorem taoVdc_low_exponent_identity {k : Nat} (hk : 3 ≤ k) :
    (taoVdcAlpha k - 2) * (taoVdcBeta k - taoVdcBeta (k - 1)) =
      taoVdcBeta (k - 1) := by
  have hp := taoVdc_two_pow_decompose (by omega : 2 ≤ k)
  have hpred := taoVdc_two_pow_pred (by omega : 2 ≤ k)
  have ha : 0 < (2 : Real) ^ (k - 2) := by positivity
  have ha1 : 1 ≤ (2 : Real) ^ (k - 2) := one_le_pow₀ (by norm_num)
  have hd : 0 < (2 : Real) ^ k - 2 := by rw [hp]; nlinarith
  have hdp : 0 < (2 : Real) ^ (k - 1) - 2 := by
    rw [hpred]
    have ha2 : 2 ≤ (2 : Real) ^ (k - 2) := by
      have : 1 ≤ k - 2 := by omega
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num : (1 : Real) ≤ 2) this : (2 : Real) ^ 1 ≤ 2 ^ (k - 2))
    nlinarith
  unfold taoVdcAlpha taoVdcBeta
  field_simp
  nlinarith

theorem taoVdc_beta_strict_decrease {k : Nat} (hk : 3 ≤ k) :
    taoVdcBeta k < taoVdcBeta (k - 1) := by
  have hprev : 2 ≤ k - 1 := by omega
  have hb := taoVdcBeta_pos hprev
  have hden : 0 < 2 * (1 + taoVdcBeta (k - 1)) := by positivity
  have hdiv : taoVdcBeta (k - 1) / (2 * (1 + taoVdcBeta (k - 1))) <
      taoVdcBeta (k - 1) := by
    apply (div_lt_iff₀ hden).2
    nlinarith [sq_pos_of_pos hb]
  have hrec := taoVdcBeta_succ hprev
  have hkEq : (k - 1) + 1 = k := by omega
  rw [hkEq] at hrec
  calc
    _ = taoVdcBeta (k - 1) / (2 * (1 + taoVdcBeta (k - 1))) := hrec
    _ < _ := hdiv

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcCrossOrderBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoVdc_high_threshold_bound {k : Nat} (hk : 2 ≤ k) {N T : Real}
    (hN : 1 ≤ N) (hT : 0 < T)
    (hhigh : N ^ (taoVdcThreshold k) ≤ T) :
    taoVdcBareFirst k N T ≤ taoVdcSecond k N T := by
  have hNp : 0 < N := by linarith
  have hb := taoVdcBeta_pos hk
  let q := T / N ^ k
  have hq : 0 < q := by unfold q; positivity
  have hqlo : N ^ (taoVdcAlpha k - 2) ≤ q := by
    have hdiv := (div_le_div_iff_of_pos_right (pow_pos hNp k)).2 hhigh
    calc
      _ = N ^ (taoVdcThreshold k - (k : Real)) := by
        congr 1
        unfold taoVdcThreshold
        ring
      _ = N ^ (taoVdcThreshold k) / N ^ (k : Real) := Real.rpow_sub hNp _ _
      _ = N ^ (taoVdcThreshold k) / N ^ k := by rw [Real.rpow_natCast]
      _ ≤ T / N ^ k := hdiv
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hNp.le _) hqlo
    (show 0 ≤ 2 * taoVdcBeta k by positivity)
  have hcore : N ^ (-taoVdcAlpha k) ≤ q ^ (2 * taoVdcBeta k) := by
    calc
      _ = N ^ ((taoVdcAlpha k - 2) * (2 * taoVdcBeta k)) := by
        rw [taoVdc_high_exponent_identity hk]
      _ = (N ^ (taoVdcAlpha k - 2)) ^ (2 * taoVdcBeta k) :=
        Real.rpow_mul hNp.le _ _
      _ ≤ _ := hpow
  have hratio : N ^ k / T = q⁻¹ := by unfold q; field_simp
  have hbare : taoVdcBareFirst k N T =
      N ^ (-taoVdcAlpha k) * q ^ (-taoVdcBeta k) := by
    unfold taoVdcBareFirst
    rw [one_div, ← Real.rpow_neg hNp.le, hratio, Real.inv_rpow hq.le,
      ← Real.rpow_neg hq.le]
  have hmul : N ^ (-taoVdcAlpha k) * q ^ (-taoVdcBeta k) ≤
      q ^ (2 * taoVdcBeta k) * q ^ (-taoVdcBeta k) :=
    mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hq.le _)
  rw [hbare]
  unfold taoVdcSecond
  change N ^ (-taoVdcAlpha k) * q ^ (-taoVdcBeta k) ≤ q ^ (taoVdcBeta k)
  calc
    _ ≤ q ^ (2 * taoVdcBeta k) * q ^ (-taoVdcBeta k) := hmul
    _ = q ^ (taoVdcBeta k) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring

theorem taoVdc_low_threshold_bound {k : Nat} (hk : 3 ≤ k) {N T : Real}
    (hN : 1 ≤ N) (hT : 0 < T)
    (hlow : T ≤ N ^ (taoVdcThreshold k)) :
    taoVdcSecond (k - 1) N T ≤ taoVdcSecond k N T := by
  have hNp : 0 < N := by linarith
  have hprev : 2 ≤ k - 1 := by omega
  have hbp := taoVdcBeta_pos hprev
  have hb := taoVdcBeta_pos (by omega : 2 ≤ k)
  have hdiff : taoVdcBeta k - taoVdcBeta (k - 1) < 0 := by
    linarith [taoVdc_beta_strict_decrease hk]
  let q := T / N ^ k
  have hq : 0 < q := by unfold q; positivity
  have hqhi : q ≤ N ^ (taoVdcAlpha k - 2) := by
    have hdiv := (div_le_div_iff_of_pos_right (pow_pos hNp k)).2 hlow
    calc
      _ ≤ N ^ (taoVdcThreshold k) / N ^ k := hdiv
      _ = N ^ (taoVdcThreshold k) / N ^ (k : Real) := by rw [Real.rpow_natCast]
      _ = N ^ (taoVdcThreshold k - (k : Real)) := (Real.rpow_sub hNp _ _).symm
      _ = N ^ (taoVdcAlpha k - 2) := by
        congr 1
        unfold taoVdcThreshold
        ring
  have hrev := Real.rpow_le_rpow_of_nonpos hq hqhi hdiff.le
  have hcore : N ^ (taoVdcBeta (k - 1)) ≤
      q ^ (taoVdcBeta k - taoVdcBeta (k - 1)) := by
    calc
      _ = N ^ ((taoVdcAlpha k - 2) *
          (taoVdcBeta k - taoVdcBeta (k - 1))) := by
        rw [taoVdc_low_exponent_identity hk]
      _ = (N ^ (taoVdcAlpha k - 2)) ^
          (taoVdcBeta k - taoVdcBeta (k - 1)) := Real.rpow_mul hNp.le _ _
      _ ≤ _ := hrev
  have hprevRatio : T / N ^ (k - 1) = q * N := by
    unfold q
    have hpow : N ^ k = N ^ (k - 1) * N := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow]
    field_simp
  unfold taoVdcSecond
  rw [hprevRatio, Real.mul_rpow hq.le hNp.le]
  change q ^ (taoVdcBeta (k - 1)) * N ^ (taoVdcBeta (k - 1)) ≤
    q ^ (taoVdcBeta k)
  have hmul : q ^ (taoVdcBeta (k - 1)) * N ^ (taoVdcBeta (k - 1)) ≤
      q ^ (taoVdcBeta (k - 1)) * q ^ (taoVdcBeta k - taoVdcBeta (k - 1)) :=
    mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg hq.le _)
  calc
    _ ≤ q ^ (taoVdcBeta (k - 1)) *
        q ^ (taoVdcBeta k - taoVdcBeta (k - 1)) := hmul
    _ = q ^ (taoVdcBeta k) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcEquationEight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVdcBareMax (k : Nat) (N T : Real) : Real :=
  max (taoVdcBareFirst k N T) (taoVdcSecond k N T)

theorem taoVdcThreshold_le_pred {k : Nat} (hk : 2 ≤ k) :
    taoVdcThreshold k ≤ (k - 1 : Nat) := by
  unfold taoVdcThreshold
  have ha := taoVdcAlpha_le_one k
  norm_num at ha ⊢
  have hkR : ((k - 1 : Nat) : Real) = (k : Real) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hkR]
  linarith

theorem taoVdcEquationEight {N T : Real} (hN : 1 ≤ N) (hT : 0 < T) (hNT : N ≤ T)
    (k : Nat) (hk : 2 ≤ k) (hupper : T ≤ N ^ k) :
    ∃ j ∈ Finset.Icc 2 k,
      taoVdcBareMax j N T ≤ taoVdcSecond k N T := by
  induction k, hk using Nat.le_induction with
  | base =>
      refine ⟨2, by simp, ?_⟩
      unfold taoVdcBareMax
      apply max_le
      · apply taoVdc_high_threshold_bound (k := 2) (by norm_num) hN hT
        norm_num [taoVdcThreshold, taoVdcAlpha]
        exact hNT
      · exact le_rfl
  | succ n hn ih =>
      have hK : 3 ≤ n + 1 := by omega
      by_cases hthreshold : N ^ (taoVdcThreshold (n + 1)) ≤ T
      · refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        unfold taoVdcBareMax
        exact max_le (taoVdc_high_threshold_bound (by omega) hN hT hthreshold) le_rfl
      · have hlow : T ≤ N ^ (taoVdcThreshold (n + 1)) := (lt_of_not_ge hthreshold).le
        have hexp := taoVdcThreshold_le_pred (k := n + 1) (by omega)
        have hpow := Real.rpow_le_rpow_of_exponent_le hN hexp
        rw [Real.rpow_natCast] at hpow
        have hnupper : T ≤ N ^ n := hlow.trans hpow
        obtain ⟨j, hj, hjbound⟩ := ih hnupper
        refine ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (by omega)⟩, ?_⟩
        exact hjbound.trans (taoVdc_low_threshold_bound hK hN hT hlow)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcEquationEightConsumer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoVdcRate_le_log_bareMax (j : Nat) {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    taoVdcRate j N T ≤ 4 * Real.log (2 + T) * taoVdcBareMax j N T := by
  have hmax1 : taoVdcBareFirst j N T ≤ taoVdcBareMax j N T := le_max_left _ _
  have hmax2 : taoVdcSecond j N T ≤ taoVdcBareMax j N T := le_max_right _ _
  have hlog : 0 ≤ Real.log (2 + T) ^ (taoVdcAlpha j) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hmax0 : 0 ≤ taoVdcBareMax j N T := by
    have hS : 0 ≤ taoVdcSecond j N T := by
      unfold taoVdcSecond
      positivity
    exact hS.trans hmax2
  have hfirst : taoVdcFirst j N T ≤ taoVdcBareMax j N T *
      Real.log (2 + T) ^ (taoVdcAlpha j) := by
    unfold taoVdcFirst taoVdcBareFirst at *
    exact mul_le_mul_of_nonneg_right hmax1 hlog
  rw [taoVdcRate_split]
  calc
    _ ≤ taoVdcBareMax j N T * Real.log (2 + T) ^ (taoVdcAlpha j) +
        taoVdcBareMax j N T := add_le_add hfirst hmax2
    _ = taoVdcBareMax j N T *
        (Real.log (2 + T) ^ (taoVdcAlpha j) + 1) := by ring
    _ ≤ taoVdcBareMax j N T * (4 * Real.log (2 + T)) :=
      mul_le_mul_of_nonneg_left (taoVdc_log_power_le_four_log j hT.le) hmax0
    _ = _ := by ring

theorem taoLogDirichlet_short_equationEight_bound (t : Real) (K N M : Nat)
    (hK : 2 ≤ K) (hN : 0 < N) (hMN : M ≤ N) (ht : t ≠ 0)
    (hNT : (N : Real) ≤ taoLogFrequency t)
    (hupper : taoLogFrequency t ≤ (N : Real) ^ K) :
    ‖∑ n ∈ taoCorputInterval (N : Int) M,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        taoVdcSecond K N (taoLogFrequency t) := by
  have hN1 : 1 ≤ (N : Real) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hT := taoLogFrequency_pos ht
  obtain ⟨j, hj, hjmax⟩ := taoVdcEquationEight hN1 hT hNT K hK hupper
  have hj2 := (Finset.mem_Icc.mp hj).1
  have hbase := taoLogDirichlet_short_vdc_bound t j N M hj2 hN hMN ht
  have hamp := taoLogDerivativeAmplitude_uniform hj2
  have hrate0 := taoVdcRate_le_log_bareMax j (N := (N : Real)) (by exact_mod_cast hN) hT
  have hlogC : 0 ≤ 4 * Real.log (2 + taoLogFrequency t) := by
    have := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    positivity
  have hrate := hrate0.trans (mul_le_mul_of_nonneg_left hjmax hlogC)
  have hcoef : 0 ≤ 256 * (2 : Real) ^ 32 := by positivity
  calc
    _ ≤ 256 * taoLogDerivativeAmplitude j ^ (2 * taoVdcAlpha j) *
        taoVdcRate j N (taoLogFrequency t) := hbase
    _ ≤ 256 * (2 : Real) ^ 32 *
        (4 * Real.log (2 + taoLogFrequency t) * taoVdcSecond K N (taoLogFrequency t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hamp (by norm_num : (0 : Real) ≤ 256)) hrate
        (taoVdcRate_pos j (by exact_mod_cast hN) hT).le hcoef
    _ = _ := by norm_num; ring

/-- Raising the minimal containing order by one makes Equation (8)
produce an actual decay factor no larger than (1/N)^beta. -/
theorem taoLogDirichlet_short_selected_decay (t : Real) (N M : Nat)
    (hN : 2 ≤ N) (hMN : M ≤ N) (ht : t ≠ 0)
    (hNT : (N : Real) ≤ taoLogFrequency t) :
    ‖∑ n ∈ taoCorputInterval (N : Int) M,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (1 / (N : Real)) ^
          (taoVdcBeta (taoFrequencyOrder N (taoLogFrequency t) hN + 1)) := by
  let k := taoFrequencyOrder N (taoLogFrequency t) hN
  have hk : 2 ≤ k := taoFrequencyOrder_two_le N (taoLogFrequency t) hN
  have hNpos : 0 < N := by omega
  have hT := taoLogFrequency_pos ht
  have hupper0 := taoFrequencyOrder_upper N (taoLogFrequency t) hN
  have hN1 : 1 ≤ (N : Real) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : Real) ^ k ≤ (N : Real) ^ (k + 1) :=
    pow_le_pow_right₀ hN1 (by omega)
  have hbase := taoLogDirichlet_short_equationEight_bound t (k + 1) N M (by omega)
    hNpos hMN ht hNT (hupper0.trans hpow)
  have hratio : taoLogFrequency t / (N : Real) ^ (k + 1) ≤ 1 / (N : Real) := by
    have hNp : 0 < (N : Real) := by positivity
    apply (div_le_div_iff₀ (pow_pos hNp (k + 1)) hNp).2
    rw [show k + 1 = k + 1 by rfl, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hupper0 hNp.le]
  have hb := taoVdcBeta_pos (by omega : 2 ≤ k + 1)
  have hdecay := Real.rpow_le_rpow (by positivity) hratio hb.le
  have hlogC : 0 ≤ (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) := by
    have := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    positivity
  unfold taoVdcSecond at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left hdecay hlogC)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDyadicSelectedDecay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoSelectedDecay (t : Real) (N : Nat) (hN : 2 ≤ N) : Real :=
  (1 / (N : Real)) ^
    (taoVdcBeta (taoFrequencyOrder N (taoLogFrequency t) hN + 1))

theorem taoSelectedDecay_nonneg (t : Real) (N : Nat) (hN : 2 ≤ N) :
    0 ≤ taoSelectedDecay t N hN := by
  unfold taoSelectedDecay
  exact Real.rpow_nonneg (by positivity) _

theorem taoDyadicWeighted_selected_decay (t σ : Real) (N M : Nat)
    (hN : 2 ≤ N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hNT : (N : Real) ≤ taoLogFrequency t) :
    ‖∑ m ∈ Finset.range M, (taoDyadicWeight N σ m : Complex) *
        (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))‖ ≤
      (N : Real) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        taoSelectedDecay t N hN) := by
  let z : Nat → Complex := fun m =>
    (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))
  let w : Nat → Real := taoDyadicWeight N σ
  let B : Real := (N : Real) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
    taoSelectedDecay t N hN)
  have hNpos : 0 < N := by omega
  have hNR : 0 < (N : Real) := by exact_mod_cast hNpos
  have hT := taoLogFrequency_pos ht
  have hB : 0 ≤ B := by
    unfold B
    have hlog := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    exact mul_nonneg hNR.le (mul_nonneg (mul_nonneg (by positivity) hlog)
      (taoSelectedDecay_nonneg t N hN))
  have hprefix (m : Nat) (hm : m ≤ M) : ‖taoPrefixSum z m‖ ≤ B := by
    have hmN := hm.trans hMN
    have h := taoLogDirichlet_short_selected_decay t N m hN hmN ht hNT
    have hsum : taoPrefixSum z m =
        ∑ n ∈ taoCorputInterval (N : Int) m,
          (n : Complex) ^ (-(t : Complex) * Complex.I) := by
      unfold taoPrefixSum z
      rw [taoCorputInterval_sum_eq_range]
      apply Finset.sum_congr rfl
      intro i _hi
      norm_cast
    rw [hsum]
    unfold B taoSelectedDecay
    simpa only [mul_comm] using (div_le_iff₀ hNR).mp h
  have hweighted := taoWeightedPrefix_norm_bound z w M hB
    (fun n _hn => taoDyadicWeight_nonneg N σ n)
    (fun n _hn => taoDyadicWeight_antitone hNpos hσ n) hprefix
  rw [show w 0 = 1 by exact taoDyadicWeight_zero hNpos σ, mul_one] at hweighted
  exact hweighted

theorem taoDyadicComplexPower_selected_decay (t σ : Real) (N M : Nat)
    (hN : 2 ≤ N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hNT : (N : Real) ≤ taoLogFrequency t) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (N : Real) ^ (1 - σ) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        taoSelectedDecay t N hN) := by
  have hNpos : 0 < N := by omega
  have hNR : 0 < (N : Real) := by exact_mod_cast hNpos
  have hweighted := taoDyadicWeighted_selected_decay t σ N M hN hMN ht hσ hNT
  have hscale : 0 ≤ (N : Real) ^ (-σ) := Real.rpow_nonneg hNR.le _
  have hmul := mul_le_mul_of_nonneg_left hweighted hscale
  have hid := taoDyadicComplexPower_sum_identity N M hNpos σ t
  have hscaleN : (N : Real) ^ (-σ) * (N : Real) = (N : Real) ^ (1 - σ) := by
    calc
      _ = (N : Real) ^ (-σ) * (N : Real) ^ (1 : Real) := by rw [Real.rpow_one]
      _ = (N : Real) ^ (-σ + 1) := by rw [Real.rpow_add hNR]
      _ = _ := by congr 1; ring
  have heq : (N : Real) ^ (-σ) * ((N : Real) *
      ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) * taoSelectedDecay t N hN)) =
      (N : Real) ^ (1 - σ) *
        ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) * taoSelectedDecay t N hN) := by
    rw [← mul_assoc, hscaleN]
  rw [← hid, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale]
  exact hmul.trans_eq heq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFrequencyOrderQuantitative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoFrequencyOrder_log_bound (N : Nat) (T : Real) (hN : 2 ≤ N)
    (hT : (N : Real) ≤ T) :
    ((taoFrequencyOrder N T hN - 1 : Nat) : Real) * Real.log N ≤ Real.log T := by
  have hNp : 0 < (N : Real) := by positivity
  have hTp : 0 < T := hNp.trans_le hT
  have hlower := taoFrequencyOrder_lower N T hN hT
  have hlog := Real.log_le_log (pow_pos hNp _) hlower
  rw [Real.log_pow] at hlog
  exact hlog

theorem taoFrequencyOrder_le_log_ratio (N : Nat) (T : Real) (hN : 2 ≤ N)
    (hT : (N : Real) ≤ T) :
    ((taoFrequencyOrder N T hN - 1 : Nat) : Real) ≤ Real.log T / Real.log N := by
  have hlogN : 0 < Real.log (N : Real) := Real.log_pos (by exact_mod_cast hN)
  exact (le_div_iff₀ hlogN).2 (taoFrequencyOrder_log_bound N T hN hT)

theorem taoFrequencyOrder_two_power_bound (N : Nat) (T : Real) (hN : 2 ≤ N)
    (hT : (N : Real) ≤ T) :
    (2 : Real) ^ (taoFrequencyOrder N T hN + 1) ≤
      4 * T ^ (Real.log 2 / Real.log N) := by
  let k := taoFrequencyOrder N T hN
  have hk : 2 ≤ k := taoFrequencyOrder_two_le N T hN
  have hNp : 0 < (N : Real) := by positivity
  have hTp : 0 < T := hNp.trans_le hT
  have horder := taoFrequencyOrder_le_log_ratio N T hN hT
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) ≤ 2) horder
  rw [Real.rpow_natCast] at hpow
  have heq : (2 : Real) ^ (Real.log T / Real.log N) =
      T ^ (Real.log 2 / Real.log N) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hTp]
    congr 1
    ring
  rw [heq] at hpow
  have hdecomp := taoVdc_two_pow_decompose (k := k + 1) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : Real) ≤ 4)
  rw [show k + 1 - 2 = k - 1 by omega] at hdecomp
  exact hdecomp.le.trans (by simpa only [mul_assoc] using hmul)

theorem taoFrequencyOrder_beta_lower (N : Nat) (T : Real) (hN : 2 ≤ N)
    (hT : (N : Real) ≤ T) :
    1 / (4 * T ^ (Real.log 2 / Real.log N)) ≤
      taoVdcBeta (taoFrequencyOrder N T hN + 1) := by
  let k := taoFrequencyOrder N T hN
  have hk : 2 ≤ k := taoFrequencyOrder_two_le N T hN
  have hpow := taoFrequencyOrder_two_power_bound N T hN hT
  have hden : 0 < (2 : Real) ^ (k + 1) - 2 := by
    have hh : (2 : Real) ^ 3 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hh
    linarith
  have hdenle : (2 : Real) ^ (k + 1) - 2 ≤
      4 * T ^ (Real.log 2 / Real.log N) := (sub_le_self _ (by norm_num)).trans hpow
  unfold taoVdcBeta
  exact one_div_le_one_div_of_le hden hdenle

theorem taoSelectedDecay_explicit (t : Real) (N : Nat) (hN : 2 ≤ N)
    (ht : t ≠ 0) (hNT : (N : Real) ≤ taoLogFrequency t) :
    taoSelectedDecay t N hN ≤
      (1 / (N : Real)) ^
        (1 / (4 * (taoLogFrequency t) ^ (Real.log 2 / Real.log N))) := by
  have hbase0 : 0 < 1 / (N : Real) := by positivity
  have hbase1 : 1 / (N : Real) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : Real) < (N : Real))).2
    exact_mod_cast (show 1 ≤ N by omega)
  have hbeta := taoFrequencyOrder_beta_lower N (taoLogFrequency t) hN hNT
  unfold taoSelectedDecay
  exact Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hbeta

theorem taoDyadicComplexPower_explicit_decay (t σ : Real) (N M : Nat)
    (hN : 2 ≤ N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hNT : (N : Real) ≤ taoLogFrequency t) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (N : Real) ^ (1 - σ) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) *
        (1 / (N : Real)) ^
          (1 / (4 * (taoLogFrequency t) ^ (Real.log 2 / Real.log N)))) := by
  have hbase := taoDyadicComplexPower_selected_decay t σ N M hN hMN ht hσ hNT
  have hdecay := taoSelectedDecay_explicit t N hN ht hNT
  have hcoef : 0 ≤ (N : Real) ^ (1 - σ) *
      ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) := by
    have hlog := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    positivity
  apply hbase.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdecay hcoef

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDyadicScaleAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoExplicitDecayExponent (T N : Real) : Real :=
  1 / (4 * T ^ (Real.log 2 / Real.log N))

theorem taoDyadic_scale_absorption {N σ T : Real} (hN : 1 ≤ N)
    (hwidth : 1 - σ ≤ taoExplicitDecayExponent T N) :
    N ^ (1 - σ) * (1 / N) ^ (taoExplicitDecayExponent T N) ≤ 1 := by
  have hNp : 0 < N := by linarith
  have hexp : 1 - σ - taoExplicitDecayExponent T N ≤ 0 := by linarith
  have hprod : N ^ (1 - σ) * (1 / N) ^ (taoExplicitDecayExponent T N) =
      N ^ (1 - σ - taoExplicitDecayExponent T N) := by
    rw [Real.div_rpow (by norm_num : (0 : Real) ≤ 1) hNp.le, Real.one_rpow,
      one_div, ← Real.rpow_neg hNp.le, ← Real.rpow_add hNp]
    congr 1 <;> ring
  rw [hprod]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN hexp

theorem taoDyadicComplexPower_log_bound_of_width (t σ : Real) (N M : Nat)
    (hN : 2 ≤ N) (hMN : M ≤ N) (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hNT : (N : Real) ≤ taoLogFrequency t)
    (hwidth : 1 - σ ≤ taoExplicitDecayExponent (taoLogFrequency t) N) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) := by
  have hbase := taoDyadicComplexPower_explicit_decay t σ N M hN hMN ht hσ hNT
  have hN1 : 1 ≤ (N : Real) := by exact_mod_cast (show 1 ≤ N by omega)
  have habsorb := taoDyadic_scale_absorption hN1 hwidth
  have hlog : 0 ≤ (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t) := by
    have := Real.log_nonneg (by linarith [taoLogFrequency_pos ht] : 1 ≤ 2 + taoLogFrequency t)
    positivity
  apply hbase.trans
  unfold taoExplicitDecayExponent at habsorb
  calc
    _ = ((N : Real) ^ (1 - σ) *
        (1 / (N : Real)) ^ (1 / (4 * taoLogFrequency t ^ (Real.log 2 / Real.log N)))) *
          ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) := by ring
    _ ≤ 1 * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) :=
      mul_le_mul_of_nonneg_right habsorb hlog
    _ = _ := one_mul _

theorem taoDyadicComplexPower_trivial_bound (t σ : Real) (N M : Nat)
    (hN : 0 < N) (hMN : M ≤ N) (hσ : 0 ≤ σ) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤ M := by
  calc
    _ ≤ ∑ m ∈ Finset.range M,
        ‖(((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range M, (1 : Real) := by
      apply Finset.sum_le_sum
      intro m _hm
      have hn : 0 < (((N + m : Nat) : Real)) := by positivity
      change ‖((((N + m : Nat) : Real) : Complex) ^
        (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤ 1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn]
      have hre : (-((σ : Complex) + (t : Complex) * Complex.I)).re = -σ := by
        simp [Complex.mul_re]
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N + m by omega)) (by linarith)
    _ = _ := by simp

theorem taoDyadicComplexPower_trivial_weighted_bound (t σ : Real) (N M : Nat)
    (hN : 0 < N) (hMN : M ≤ N) (hσ : 0 ≤ σ) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (M : Real) * (N : Real) ^ (-σ) := by
  have hNR : 0 < (N : Real) := by exact_mod_cast hN
  calc
    _ ≤ ∑ m ∈ Finset.range M,
        ‖(((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range M, (N : Real) ^ (-σ) := by
      apply Finset.sum_le_sum
      intro m _hm
      have hn : 0 < (((N + m : Nat) : Real)) := by positivity
      change ‖((((N + m : Nat) : Real) : Complex) ^
        (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤ (N : Real) ^ (-σ)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn]
      have hre : (-((σ : Complex) + (t : Complex) * Complex.I)).re = -σ := by
        simp [Complex.mul_re]
      rw [hre]
      exact Real.rpow_le_rpow_of_nonpos hNR (by exact_mod_cast (show N ≤ N + m by omega)) (by linarith)
    _ = _ := by simp [nsmul_eq_mul]

theorem taoDyadicComplexPower_trivial_scale_bound (t σ : Real) (N M : Nat)
    (hN : 0 < N) (hMN : M ≤ N) (hσ : 0 ≤ σ) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (N : Real) ^ (1 - σ) := by
  have hbase := taoDyadicComplexPower_trivial_weighted_bound t σ N M hN hMN hσ
  have hMR : (M : Real) ≤ N := by exact_mod_cast hMN
  have hdecay : 0 ≤ (N : Real) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  apply hbase.trans
  calc
    _ ≤ (N : Real) * (N : Real) ^ (-σ) := mul_le_mul_of_nonneg_right hMR hdecay
    _ = (N : Real) ^ (1 - σ) := by
      have hNR : 0 < (N : Real) := by exact_mod_cast hN
      calc
        _ = (N : Real) ^ (1 : Real) * (N : Real) ^ (-σ) := by rw [Real.rpow_one]
        _ = (N : Real) ^ (1 + -σ) := by rw [Real.rpow_add hNR]
        _ = _ := by congr 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFiniteDyadicAggregation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoDyadicBlock (f : Nat → Complex) (r : Nat) : Complex :=
  ∑ m ∈ Finset.range (2 ^ r), f (2 ^ r + m)

theorem taoDyadicBlock_eq_Ico (f : Nat → Complex) (r : Nat) :
    taoDyadicBlock f r = ∑ n ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), f n := by
  unfold taoDyadicBlock
  rw [Finset.sum_Ico_eq_sum_range]
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
    rw [pow_succ]
    omega
  rw [hpow, Nat.add_sub_cancel_left]

theorem taoFiniteDyadic_decomposition (f : Nat → Complex) (J : Nat) :
    (∑ r ∈ Finset.range J, taoDyadicBlock f r) =
      ∑ n ∈ Finset.Ico 1 (2 ^ J), f n := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Finset.sum_range_succ, ih, taoDyadicBlock_eq_Ico]
      rw [Finset.sum_Ico_consecutive]
      · exact one_le_pow₀ (by norm_num)
      · rw [pow_succ]
        omega

theorem taoFiniteDyadic_norm_bound (F : Nat → Complex) (J : Nat) {L : Real}
    (hL : 0 ≤ L) (hblock : ∀ r < J, ‖F r‖ ≤ L) :
    ‖∑ r ∈ Finset.range J, F r‖ ≤ (J : Real) * L := by
  calc
    _ ≤ ∑ r ∈ Finset.range J, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range J, L := by
      apply Finset.sum_le_sum
      intro r hr
      exact hblock r (Finset.mem_range.mp hr)
    _ = _ := by simp [nsmul_eq_mul]

theorem taoFiniteDyadic_partial_sum_bound (f : Nat → Complex) (J : Nat) {L : Real}
    (hL : 0 ≤ L) (hblock : ∀ r < J, ‖taoDyadicBlock f r‖ ≤ L) :
    ‖∑ n ∈ Finset.Ico 1 (2 ^ J), f n‖ ≤ (J : Real) * L := by
  rw [← taoFiniteDyadic_decomposition]
  exact taoFiniteDyadic_norm_bound (taoDyadicBlock f) J hL hblock

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFiniteDyadicZetaBlocks -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoZetaTerm (σ t : Real) (n : Nat) : Complex :=
  (n : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I))

theorem taoDyadicBlock_zeta_eq (σ t : Real) (r : Nat) :
    taoDyadicBlock (taoZetaTerm σ t) r =
      ∑ m ∈ Finset.range (2 ^ r),
        (((2 ^ r + m : Nat) : Complex) ^ (-((σ : Complex) + (t : Complex) * Complex.I))) := rfl

/-- Finite dyadic aggregation of every scale satisfying the explicit
Littlewood width condition. The exceptional N=1 block is handled by
the literal one-term estimate. -/
theorem taoFiniteDyadic_zeta_good_scales (t σ : Real) (J : Nat)
    (ht : t ≠ 0) (hσ : 0 ≤ σ)
    (hfrequency : ∀ r, 1 ≤ r → r < J → ((2 ^ r : Nat) : Real) ≤ taoLogFrequency t)
    (hwidth : ∀ r, 1 ≤ r → r < J →
      1 - σ ≤ taoExplicitDecayExponent (taoLogFrequency t) ((2 ^ r : Nat) : Real)) :
    ‖∑ n ∈ Finset.Ico 1 (2 ^ J), taoZetaTerm σ t n‖ ≤
      (J : Real) * ((2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) := by
  let L : Real := (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)
  have hT := taoLogFrequency_pos ht
  have hL : 0 ≤ L := by
    unfold L
    have hlog := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    positivity
  have hLone : 1 ≤ L := by
    unfold L
    have hlog := taoSecondDerivative_log_lower hT.le
    have hp : (2 : Real) ≤ 2 ^ 42 := by norm_num
    nlinarith [mul_le_mul hp hlog (by norm_num : (0 : Real) ≤ 1 / 2)
      (by positivity : (0 : Real) ≤ 2 ^ 42)]
  apply taoFiniteDyadic_partial_sum_bound (taoZetaTerm σ t) J hL
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    have htriv := taoDyadicComplexPower_trivial_bound t σ 1 1 (by norm_num) le_rfl hσ
    rw [taoDyadicBlock_zeta_eq]
    exact htriv.trans (by simpa only [Nat.cast_one] using hLone)
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hNr : 2 ≤ 2 ^ r := by
      exact (pow_le_pow_right₀ (by norm_num) hr1 : 2 ^ 1 ≤ 2 ^ r)
    have hgood := taoDyadicComplexPower_log_bound_of_width t σ (2 ^ r) (2 ^ r)
      hNr le_rfl ht hσ (hfrequency r hr1 hr) (hwidth r hr1 hr)
    rw [taoDyadicBlock_zeta_eq]
    exact hgood

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFiniteDyadicMixed -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- Mixed finite dyadic aggregation: scales below R use the weighted
trivial estimate, while scales from R onward use oscillatory absorption. -/
theorem taoFiniteDyadic_zeta_mixed_scales (t σ : Real) (R J : Nat)
    (ht : t ≠ 0) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hR : 1 ≤ R) (hRJ : R ≤ J)
    (hfrequency : ∀ r, R ≤ r → r < J → ((2 ^ r : Nat) : Real) ≤ taoLogFrequency t)
    (hwidth : ∀ r, R ≤ r → r < J →
      1 - σ ≤ taoExplicitDecayExponent (taoLogFrequency t) ((2 ^ r : Nat) : Real)) :
    ‖∑ n ∈ Finset.Ico 1 (2 ^ J), taoZetaTerm σ t n‖ ≤
      (J : Real) * (((2 ^ R : Nat) : Real) ^ (1 - σ) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) := by
  let S : Real := (((2 ^ R : Nat) : Real) ^ (1 - σ))
  let L : Real := (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)
  have hT := taoLogFrequency_pos ht
  have hS : 0 ≤ S := by unfold S; positivity
  have hL : 0 ≤ L := by
    unfold L
    have hlog := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    positivity
  apply taoFiniteDyadic_partial_sum_bound (taoZetaTerm σ t) J (add_nonneg hS hL)
  intro r hrJ
  by_cases hrR : r < R
  · have hNpos : 0 < 2 ^ r := by positivity
    have htriv := taoDyadicComplexPower_trivial_scale_bound t σ (2 ^ r) (2 ^ r)
      hNpos le_rfl hσ0
    have hpowNat : 2 ^ r ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow : (((2 ^ r : Nat) : Real)) ≤ ((2 ^ R : Nat) : Real) := by exact_mod_cast hpowNat
    have hscale : (((2 ^ r : Nat) : Real)) ^ (1 - σ) ≤
        (((2 ^ R : Nat) : Real)) ^ (1 - σ) :=
      Real.rpow_le_rpow (by positivity) hpow (by linarith)
    rw [taoDyadicBlock_zeta_eq]
    exact htriv.trans (hscale.trans (le_add_of_nonneg_right hL))
  · have hRr : R ≤ r := by omega
    have hr1 : 1 ≤ r := hR.trans hRr
    have hNr : 2 ≤ 2 ^ r :=
      (pow_le_pow_right₀ (by norm_num) hr1 : 2 ^ 1 ≤ 2 ^ r)
    have hgood := taoDyadicComplexPower_log_bound_of_width t σ (2 ^ r) (2 ^ r)
      hNr le_rfl ht hσ0 (hfrequency r hRr hrJ) (hwidth r hRr hrJ)
    rw [taoDyadicBlock_zeta_eq]
    exact hgood.trans (le_add_of_nonneg_left hS)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDyadicEndpointConditions -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoExplicitDecayExponent_mono_scale {T N₁ N₂ : Real}
    (hT : 1 ≤ T) (hN₁ : 1 < N₁) (hN : N₁ ≤ N₂) :
    taoExplicitDecayExponent T N₁ ≤ taoExplicitDecayExponent T N₂ := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog1 : 0 < Real.log N₁ := Real.log_pos hN₁
  have hlogN := Real.log_le_log (by linarith : 0 < N₁) hN
  have hratio : Real.log 2 / Real.log N₂ ≤ Real.log 2 / Real.log N₁ :=
    div_le_div_of_nonneg_left hlog2 hlog1 hlogN
  have hpow := Real.rpow_le_rpow_of_exponent_le hT hratio
  have hden : 0 < 4 * T ^ (Real.log 2 / Real.log N₂) := by positivity
  unfold taoExplicitDecayExponent
  exact one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_left hpow (by norm_num))

theorem taoFiniteDyadic_zeta_endpoint_conditions (t σ : Real) (R J : Nat)
    (ht : t ≠ 0) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hR : 1 ≤ R) (hRJ : R ≤ J)
    (hT1 : 1 ≤ taoLogFrequency t)
    (hTop : (((2 ^ J : Nat) : Real)) ≤ taoLogFrequency t)
    (hWidthR : 1 - σ ≤
      taoExplicitDecayExponent (taoLogFrequency t) (((2 ^ R : Nat) : Real))) :
    ‖∑ n ∈ Finset.Ico 1 (2 ^ J), taoZetaTerm σ t n‖ ≤
      (J : Real) * ((((2 ^ R : Nat) : Real)) ^ (1 - σ) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) := by
  apply taoFiniteDyadic_zeta_mixed_scales t σ R J ht hσ0 hσ1 hR hRJ
  · intro r _hRr hrJ
    have hpowNat : 2 ^ r ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow : (((2 ^ r : Nat) : Real)) ≤ ((2 ^ J : Nat) : Real) := by exact_mod_cast hpowNat
    exact hpow.trans hTop
  · intro r hRr _hrJ
    have hpowNat : 2 ^ R ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hRr
    have hpow : (((2 ^ R : Nat) : Real)) ≤ ((2 ^ r : Nat) : Real) := by exact_mod_cast hpowNat
    have hbase : (1 : Real) < ((2 ^ R : Nat) : Real) := by
      have : 2 ≤ 2 ^ R := (pow_le_pow_right₀ (by norm_num) hR : 2 ^ 1 ≤ 2 ^ R)
      exact_mod_cast this
    exact hWidthR.trans (taoExplicitDecayExponent_mono_scale hT1 hbase hpow)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory


def taoZetaEulerKernel (s : Complex) (x : Real) : Complex :=
  (x : Complex) ^ (-s)

def taoZetaEulerKernelDerivative (s : Complex) (x : Real) : Complex :=
  (-s) * (x : Complex) ^ (-s - 1)

theorem taoZetaEulerKernel_hasDerivAt {s : Complex} {x : Real} (hs : s ≠ 0) (hx : 0 < x) :
    HasDerivAt (taoZetaEulerKernel s) (taoZetaEulerKernelDerivative s x) x := by
  exact hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)

theorem taoZetaEulerKernelDerivative_norm {s : Complex} {x : Real} (hx : 0 < x) :
    ‖taoZetaEulerKernelDerivative s x‖ = ‖s‖ * x ^ (-s.re - 1) := by
  unfold taoZetaEulerKernelDerivative
  rw [Complex.norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  congr 2 <;> simp

theorem taoZetaEulerKernelDerivative_norm_le {s : Complex} {n x : Real}
    (hs : 0 < s.re) (hn : 0 < n) (hnx : n ≤ x) :
    ‖taoZetaEulerKernelDerivative s x‖ ≤ ‖s‖ * n ^ (-s.re - 1) := by
  rw [taoZetaEulerKernelDerivative_norm (hn.trans_le hnx)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hn hnx (by linarith)) (norm_nonneg _)

theorem taoZetaEulerKernel_unit_difference {s : Complex} {n x : Real}
    (hs : 0 < s.re) (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n + 1)) :
    ‖taoZetaEulerKernel s n - taoZetaEulerKernel s x‖ ≤
      ‖s‖ * n ^ (-s.re - 1) := by
  have hnpos : 0 < n := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (taoZetaEulerKernel_hasDerivAt hs0 (hnpos.trans_le hy.1)).hasDerivWithinAt)
    (fun y hy => taoZetaEulerKernelDerivative_norm_le hs hnpos hy.1)
    (convex_Icc n (n + 1)) (Set.left_mem_Icc.mpr (by linarith)) hx
  have hdist : ‖x - n‖ ≤ (1 : Real) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  have hD : 0 ≤ ‖s‖ * n ^ (-s.re - 1) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left hdist hD)
  simpa only [norm_sub_rev, mul_one] using h'

theorem taoZetaEulerKernel_unit_integral_error {s : Complex} {n : Real}
    (hs : 0 < s.re) (hn : 1 ≤ n) :
    ‖taoZetaEulerKernel s n - ∫ x in n..n + 1, taoZetaEulerKernel s x‖ ≤
      ‖s‖ * n ^ (-s.re - 1) := by
  have hnpos : 0 < n := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hcont : ContinuousOn (taoZetaEulerKernel s) (Set.Icc n (n + 1)) :=
    fun x hx => (taoZetaEulerKernel_hasDerivAt hs0 (hnpos.trans_le hx.1)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (taoZetaEulerKernel s) volume n (n + 1) :=
    hcont.intervalIntegrable_of_Icc (by linarith : n ≤ n + 1)
  have hid : (∫ x in n..n + 1, (taoZetaEulerKernel s n - taoZetaEulerKernel s x)) =
      taoZetaEulerKernel s n - ∫ x in n..n + 1, taoZetaEulerKernel s x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const]
    simp only [show n + 1 - n = 1 by ring, one_smul]
  rw [← hid]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := n) (b := n + 1) (C := ‖s‖ * n ^ (-s.re - 1))
    (fun x hx => by
      have hx' : x ∈ Set.Icc n (n + 1) := by
        rw [Set.uIoc_of_le (by linarith : n ≤ n + 1)] at hx
        exact ⟨hx.1.le, hx.2⟩
      exact taoZetaEulerKernel_unit_difference hs hn hx')
  simpa only [show |n + 1 - n| = 1 by rw [show n + 1 - n = 1 by ring, abs_one], mul_one] using hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerFiniteTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory
open scoped BigOperators


theorem taoZetaEuler_power_sum_bound {σ a : Real} (hσ : 0 < σ) (ha : 1 ≤ a) (M : Nat) :
    (∑ m ∈ Finset.range M, (a + m) ^ (-σ - 1)) ≤
      a ^ (-σ) * (1 + 1 / σ) := by
  have hapos : 0 < a := by linarith
  cases M with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
  | succ M =>
      rw [Finset.sum_range_succ']
      rw [add_comm]
      simp only [Nat.cast_zero, add_zero]
      have hanti : AntitoneOn (fun x : Real => x ^ (-σ - 1)) (Set.Icc a (a + M)) := by
        intro x hx y hy hxy
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
      have htail := hanti.sum_le_integral
      have hzero : (0 : Real) ∉ Set.uIcc a (a + M) := by
        have hM0 : (0 : Real) ≤ M := by positivity
        rw [Set.uIcc_of_le (by linarith : a ≤ a + M)]
        intro h
        linarith [h.1]
      have hint : (∫ x in a..a + M, x ^ (-σ - 1)) =
          ((a + M) ^ (-σ) - a ^ (-σ)) / (-σ) := by
        have h := integral_rpow (a := a) (b := a + M) (r := -σ - 1)
          (Or.inr ⟨(by linarith : -σ - 1 ≠ -1), hzero⟩)
        have hexp : -σ - 1 + 1 = -σ := by ring
        rw [hexp] at h
        exact h
      rw [hint] at htail
      have hnonneg : 0 ≤ (a + M) ^ (-σ) := Real.rpow_nonneg (by positivity) _
      have htail' : (∑ i ∈ Finset.range M, (a + (i + 1 : Nat)) ^ (-σ - 1)) ≤
          a ^ (-σ) / σ := by
        apply htail.trans
        have heq : ((a + M) ^ (-σ) - a ^ (-σ)) / (-σ) =
            (a ^ (-σ) - (a + M) ^ (-σ)) / σ := by
          field_simp
          ring
        rw [heq]
        apply (div_le_div_iff_of_pos_right hσ).2
        nlinarith
      have haexp : a ^ (-σ - 1) ≤ a ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le ha (by linarith)
      calc
        _ ≤ a ^ (-σ) + a ^ (-σ) / σ := add_le_add haexp htail'
        _ = a ^ (-σ) * (1 + 1 / σ) := by ring

theorem taoZetaEuler_finite_error_identity {s : Complex} {a : Real} (ha : 1 ≤ a) (M : Nat) :
    (∑ m ∈ Finset.range M,
        (taoZetaEulerKernel s (a + m) - ∫ x in a + m..a + m + 1, taoZetaEulerKernel s x)) =
      (∑ m ∈ Finset.range M, taoZetaEulerKernel s (a + m)) -
        ∫ x in a..a + M, taoZetaEulerKernel s x := by
  have hint (m : Nat) (hm : m < M) :
      IntervalIntegrable (taoZetaEulerKernel s) volume (a + m) (a + (m + 1 : Nat)) := by
    have hzero : (0 : Real) ∉ Set.uIcc (a + m) (a + (m + 1 : Nat)) := by
      rw [Set.uIcc_of_le (by push_cast; linarith)]
      intro h
      linarith [ha, h.1]
    exact intervalIntegral.intervalIntegrable_cpow (r := -s) (Or.inr hzero)
  rw [Finset.sum_sub_distrib]
  congr 1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, add_assoc] using hsum

theorem taoZetaEuler_finite_tail_error {s : Complex} {a : Real}
    (hs : 0 < s.re) (ha : 1 ≤ a) (M : Nat) :
    ‖(∑ m ∈ Finset.range M, taoZetaEulerKernel s (a + m)) -
        ∫ x in a..a + M, taoZetaEulerKernel s x‖ ≤
      ‖s‖ * a ^ (-s.re) * (1 + 1 / s.re) := by
  rw [← taoZetaEuler_finite_error_identity ha]
  calc
    _ ≤ ∑ m ∈ Finset.range M,
        ‖taoZetaEulerKernel s (a + m) - ∫ x in a + m..a + m + 1,
          taoZetaEulerKernel s x‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range M, ‖s‖ * (a + m) ^ (-s.re - 1) := by
      apply Finset.sum_le_sum
      intro m _hm
      exact taoZetaEulerKernel_unit_integral_error hs (by
        have hm0 : (0 : Real) ≤ m := by positivity
        linarith)
    _ = ‖s‖ * ∑ m ∈ Finset.range M, (a + m) ^ (-s.re - 1) := by rw [Finset.mul_sum]
    _ ≤ ‖s‖ * (a ^ (-s.re) * (1 + 1 / s.re)) :=
      mul_le_mul_of_nonneg_left (taoZetaEuler_power_sum_bound hs ha M) (norm_nonneg _)
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerApproximation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory
open scoped BigOperators


theorem taoZetaEuler_integral_formula {s : Complex} {a b : Real}
    (hs1 : s ≠ 1) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, taoZetaEulerKernel s x) =
      ((b : Complex) ^ (1 - s) - (a : Complex) ^ (1 - s)) / (1 - s) := by
  have hzero : (0 : Real) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1]
  have h := integral_cpow (a := a) (b := b) (r := -s)
    (Or.inr ⟨fun h => hs1 (neg_inj.mp h), hzero⟩)
  unfold taoZetaEulerKernel
  have hexp : -s + 1 = 1 - s := by ring
  rw [hexp] at h
  exact h

theorem taoZetaEuler_finite_truncation_error {s : Complex} {a : Real}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (ha : 1 ≤ a) (M : Nat) :
    ‖(∑ m ∈ Finset.range M, taoZetaEulerKernel s (a + m)) -
        (((a : Complex) ^ (1 - s) - ((a + M : Real) : Complex) ^ (1 - s)) / (s - 1))‖ ≤
      ‖s‖ * a ^ (-s.re) * (1 + 1 / s.re) := by
  have htail := taoZetaEuler_finite_tail_error hs ha M
  have hint := taoZetaEuler_integral_formula hs1 (by linarith : 0 < a)
    (show a ≤ a + M by
      have hM : (0 : Real) ≤ M := by positivity
      exact le_add_of_nonneg_right hM)
  rw [hint] at htail
  have hfrac : (((a + M : Real) : Complex) ^ (1 - s) - (a : Complex) ^ (1 - s)) / (1 - s) =
      ((a : Complex) ^ (1 - s) - ((a + M : Real) : Complex) ^ (1 - s)) / (s - 1) := by
    rw [show 1 - s = -(s - 1) by ring, div_neg]
    congr 1
    ring
  rw [hfrac] at htail
  exact htail

def taoZetaEulerApprox (s : Complex) (N : Nat) : Complex :=
  (∑ n ∈ Finset.Ico 1 N, (n : Complex) ^ (-s)) +
    (N : Complex) ^ (1 - s) / (s - 1)

theorem taoZetaEulerApprox_sub {s : Complex} {A B : Nat}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ‖taoZetaEulerApprox s B - taoZetaEulerApprox s A‖ ≤
      ‖s‖ * (A : Real) ^ (-s.re) * (1 + 1 / s.re) := by
  have hsum : (∑ n ∈ Finset.Ico 1 B, (n : Complex) ^ (-s)) -
      (∑ n ∈ Finset.Ico 1 A, (n : Complex) ^ (-s)) =
      ∑ n ∈ Finset.Ico A B, (n : Complex) ^ (-s) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ A) hAB]
    abel
  have hrange : (∑ n ∈ Finset.Ico A B, (n : Complex) ^ (-s)) =
      ∑ m ∈ Finset.range (B - A), taoZetaEulerKernel s ((A : Real) + m) := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _hm
    unfold taoZetaEulerKernel
    norm_cast
  have hAR : (1 : Real) ≤ A := by exact_mod_cast hA
  have htail := taoZetaEuler_finite_truncation_error hs hs1 hAR (B - A)
  rw [← hrange] at htail
  have hcast : ((A : Real) + (B - A : Nat) : Real) = B := by
    rw [Nat.cast_sub hAB]
    push_cast
    ring
  rw [hcast] at htail
  have heq : taoZetaEulerApprox s B - taoZetaEulerApprox s A =
      (∑ n ∈ Finset.Ico A B, (n : Complex) ^ (-s)) -
        (((A : Complex) ^ (1 - s) - (B : Complex) ^ (1 - s)) / (s - 1)) := by
    unfold taoZetaEulerApprox
    calc
      _ = ((∑ n ∈ Finset.Ico 1 B, (n : Complex) ^ (-s)) -
          (∑ n ∈ Finset.Ico 1 A, (n : Complex) ^ (-s))) -
          (((A : Complex) ^ (1 - s) - (B : Complex) ^ (1 - s)) / (s - 1)) := by ring
      _ = _ := by rw [hsum]
  rw [heq]
  exact htail

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem taoZetaEulerApprox_cauchy {s : Complex} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    CauchySeq (taoZetaEulerApprox s) := by
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  let C : Real := ‖s‖ * (1 + 1 / s.re)
  have hC : 0 ≤ C := by
    unfold C
    have : 0 ≤ 1 + 1 / s.re := by positivity
    positivity
  have hpow : Tendsto (fun n : Nat => (n : Real) ^ (-s.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun n : Nat => C * (n : Real) ^ (-s.re)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hsmall : ∀ᶠ n : Nat in atTop, C * (n : Real) ^ (-s.re) < ε :=
    (tendsto_order.1 htend).2 ε hε
  have hone : ∀ᶠ n : Nat in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨N, hNsmall, hNone⟩ := (hsmall.and hone).exists
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hbound := taoZetaEulerApprox_sub hs hs1 hNone hn
  have hconst : ‖s‖ * (N : Real) ^ (-s.re) * (1 + 1 / s.re) =
      C * (N : Real) ^ (-s.re) := by unfold C; ring
  rw [hconst] at hbound
  exact hbound.trans_lt hNsmall

def taoZetaEulerLimit (s : Complex) : Complex :=
  limUnder atTop (taoZetaEulerApprox s)

theorem taoZetaEulerApprox_tendsto {s : Complex} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Tendsto (taoZetaEulerApprox s) atTop (𝓝 (taoZetaEulerLimit s)) :=
  (taoZetaEulerApprox_cauchy hs hs1).tendsto_limUnder

theorem taoZetaEulerLimit_truncation_error {s : Complex}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (N : Nat) (hN : 1 ≤ N) :
    ‖taoZetaEulerLimit s - taoZetaEulerApprox s N‖ ≤
      ‖s‖ * (N : Real) ^ (-s.re) * (1 + 1 / s.re) := by
  have hconst : Tendsto (fun _ : Nat => taoZetaEulerApprox s N) atTop
      (𝓝 (taoZetaEulerApprox s N)) := tendsto_const_nhds
  have htend := (taoZetaEulerApprox_tendsto hs hs1).sub hconst
  have hnorm : Tendsto (fun M => ‖taoZetaEulerApprox s M - taoZetaEulerApprox s N‖)
      atTop (𝓝 ‖taoZetaEulerLimit s - taoZetaEulerApprox s N‖) := htend.norm
  have hevent : ∀ᶠ M : Nat in atTop,
      ‖taoZetaEulerApprox s M - taoZetaEulerApprox s N‖ ≤
        ‖s‖ * (N : Real) ^ (-s.re) * (1 + 1 / s.re) := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    exact taoZetaEulerApprox_sub hs hs1 hN hNM
  have hle := le_of_tendsto hnorm hevent
  simpa only [norm_sub_rev] using hle

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerIdentification -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology
open scoped BigOperators


theorem taoZetaEuler_partial_eq_range {s : Complex} (hs : 1 < s.re) {N : Nat} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (n : Complex) ^ (-s)) =
      ∑ n ∈ Finset.range N, 1 / (n : Complex) ^ s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) hN]
  simp [Complex.zero_cpow hs0]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Complex.cpow_neg]

theorem taoZetaEuler_partial_tendsto {s : Complex} (hs : 1 < s.re) :
    Tendsto (fun N : Nat => ∑ n ∈ Finset.Ico 1 N, (n : Complex) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
  have hsum : Summable (fun n : Nat => 1 / (n : Complex) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  have hz := hsum.hasSum
  rw [← zeta_eq_tsum_one_div_nat_cpow hs] at hz
  have hrange := hz.tendsto_sum_nat
  apply Filter.Tendsto.congr' _ hrange
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (taoZetaEuler_partial_eq_range hs hN).symm

theorem taoZetaEuler_correction_tendsto {s : Complex} (hs : 1 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun N : Nat => (N : Complex) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
  have hexp : 0 < s.re - 1 := by linarith
  have hreal : Tendsto (fun N : Nat => (N : Real) ^ (1 - s.re)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
    simpa only [neg_sub] using! h
  have hnorm : Tendsto (fun N : Nat => ‖(N : Complex) ^ (1 - s) / (s - 1)‖)
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : Nat => (N : Real) ^ (1 - s.re) / ‖s - 1‖)
        atTop (𝓝 0) := by simpa only [zero_div] using hreal.div_const ‖s - 1‖
    apply Filter.Tendsto.congr' _ hdiv
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : Real) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Complex.norm_div]
    change (N : Real) ^ (1 - s.re) / ‖s - 1‖ =
      ‖(((N : Real) : Complex) ^ (1 - s))‖ / ‖s - 1‖
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    congr 2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

theorem taoZetaEulerApprox_tendsto_riemannZeta {s : Complex} (hs : 1 < s.re) (hs1 : s ≠ 1) :
    Tendsto (taoZetaEulerApprox s) atTop (𝓝 (riemannZeta s)) := by
  unfold taoZetaEulerApprox
  simpa only [add_zero] using (taoZetaEuler_partial_tendsto hs).add
    (taoZetaEuler_correction_tendsto hs hs1)

theorem taoZetaEulerLimit_eq_riemannZeta {s : Complex} (hs : 1 < s.re) (hs1 : s ≠ 1) :
    taoZetaEulerLimit s = riemannZeta s := by
  exact tendsto_nhds_unique (taoZetaEulerApprox_tendsto (by linarith) hs1)
    (taoZetaEulerApprox_tendsto_riemannZeta hs hs1)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerDomains -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

def taoZetaUpperDomain : Set Complex := {s | 0 < s.re ∧ 0 < s.im}
def taoZetaLowerDomain : Set Complex := {s | 0 < s.re ∧ s.im < 0}

theorem taoZetaUpperDomain_isOpen : IsOpen taoZetaUpperDomain := by
  exact (isOpen_lt continuous_const Complex.continuous_re).and
    (isOpen_lt continuous_const Complex.continuous_im)

theorem taoZetaLowerDomain_isOpen : IsOpen taoZetaLowerDomain := by
  exact (isOpen_lt continuous_const Complex.continuous_re).and
    (isOpen_lt Complex.continuous_im continuous_const)

theorem taoZetaUpperDomain_convex : Convex Real taoZetaUpperDomain := by
  exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)

theorem taoZetaLowerDomain_convex : Convex Real taoZetaLowerDomain := by
  exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)

theorem taoZetaEulerApprox_differentiableOn (N : Nat) (hN : 1 ≤ N) :
    DifferentiableOn Complex (fun s => taoZetaEulerApprox s N) ({1}ᶜ) := by
  intro s hs
  unfold taoZetaEulerApprox
  have hs1 : s ≠ 1 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hs
  have hsum : DifferentiableAt Complex
      (fun z => ∑ n ∈ Finset.Ico 1 N, (n : Complex) ^ (-z)) s := by
    have hterm : ∀ n ∈ Finset.Ico 1 N,
        DifferentiableAt Complex (fun z => (n : Complex) ^ (-z)) s := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn0 : (n : Complex) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact differentiableAt_id.neg.const_cpow (Or.inl hn0)
    exact (HasDerivAt.fun_sum (u := Finset.Ico 1 N)
      (fun n hn => (hterm n hn).hasDerivAt)).differentiableAt
  have hN0 : (N : Complex) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hinner : DifferentiableAt Complex (fun z : Complex => 1 - z) s :=
    (differentiableAt_const (c := (1 : Complex))).sub differentiableAt_id
  have hnum : DifferentiableAt Complex (fun z => (N : Complex) ^ (1 - z)) s :=
    hinner.const_cpow (c := (N : Complex)) (Or.inl hN0)
  have hden : DifferentiableAt Complex (fun z => z - 1) s :=
    differentiableAt_id.sub (differentiableAt_const (c := (1 : Complex)))
  exact (hsum.add (hnum.div hden (sub_ne_zero.mpr hs1))).differentiableWithinAt

theorem taoZetaEulerApprox_differentiableOn_upper (N : Nat) (hN : 1 ≤ N) :
    DifferentiableOn Complex (fun s => taoZetaEulerApprox s N) taoZetaUpperDomain :=
  (taoZetaEulerApprox_differentiableOn N hN).mono (by
    intro s hs
    have him : 0 < s.im := hs.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    rw [h] at him
    norm_num at him)

theorem taoZetaEulerApprox_differentiableOn_lower (N : Nat) (hN : 1 ≤ N) :
    DifferentiableOn Complex (fun s => taoZetaEulerApprox s N) taoZetaLowerDomain :=
  (taoZetaEulerApprox_differentiableOn N hN).mono (by
    intro s hs
    have him : s.im < 0 := hs.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    rw [h] at him
    norm_num at him)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerLocallyUniform -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem taoZetaEulerApprox_tendstoUniformlyOn_compact {K : Set Complex}
    (hK : IsCompact K) (hre : ∀ s ∈ K, 0 < s.re) (hs1 : ∀ s ∈ K, s ≠ 1) :
    TendstoUniformlyOn (fun N s => taoZetaEulerApprox s N) taoZetaEulerLimit atTop K := by
  by_cases hKe : K = ∅
  · subst K
    simp [TendstoUniformlyOn]
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
  obtain ⟨s₀, hs₀K, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  let δ : Real := s₀.re
  have hδ : 0 < δ := hre s₀ hs₀K
  have hδle : ∀ s ∈ K, δ ≤ s.re := fun s hs => hmin hs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  have hC' : ∀ s ∈ K, ‖s‖ ≤ C := by
    intro s hs
    simpa only [Real.norm_eq_abs, abs_norm] using hC s hs
  have hC0 : 0 ≤ C := by
    obtain ⟨s, hs⟩ := hKne
    exact (norm_nonneg s).trans (hC' s hs)
  rw [Metric.uniformity_basis_dist_le.tendstoUniformlyOn_iff_of_uniformity]
  intro ε hε
  let D : Real := C * (1 + 1 / δ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hpow : Tendsto (fun N : Nat => D * (N : Real) ^ (-δ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using! tendsto_const_nhds.mul h
  have hsmall : ∀ᶠ N : Nat in atTop, D * (N : Real) ^ (-δ) ≤ ε :=
    ((tendsto_order.1 hpow).2 ε hε).mono (fun _ h => h.le)
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hNsmall hN1
  intro s hsK
  rw [dist_eq_norm]
  have hbase := taoZetaEulerLimit_truncation_error (hre s hsK) (hs1 s hsK) N hN1
  have hNreal : (1 : Real) ≤ N := by exact_mod_cast hN1
  have hsexp : (N : Real) ^ (-s.re) ≤ (N : Real) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hNreal (neg_le_neg (hδle s hsK))
  have hone : 1 + 1 / s.re ≤ 1 + 1 / δ := by
    have hinv := one_div_le_one_div_of_le hδ (hδle s hsK)
    linarith
  have hfactor : ‖s‖ * (N : Real) ^ (-s.re) * (1 + 1 / s.re) ≤
      D * (N : Real) ^ (-δ) := by
    unfold D
    have hp1 := mul_le_mul (hC' s hsK) hsexp (Real.rpow_nonneg (by positivity) _) hC0
    have hone0 : 0 ≤ 1 + 1 / s.re := by positivity [hre s hsK]
    have hCN : 0 ≤ C * (N : Real) ^ (-δ) := mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _)
    have hp2 := mul_le_mul hp1 hone hone0 hCN
    nlinarith
  exact hbase.trans (hfactor.trans hNsmall)

theorem taoZetaEulerApprox_tendstoLocallyUniformlyOn_upper :
    TendstoLocallyUniformlyOn (fun N s => taoZetaEulerApprox s N) taoZetaEulerLimit atTop
      taoZetaUpperDomain := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact taoZetaUpperDomain_isOpen]
  intro K hKU hK
  exact taoZetaEulerApprox_tendstoUniformlyOn_compact hK
    (fun s hs => (hKU hs).1) (fun s hs h => by
      have him := (hKU hs).2
      rw [h] at him
      norm_num at him)

theorem taoZetaEulerApprox_tendstoLocallyUniformlyOn_lower :
    TendstoLocallyUniformlyOn (fun N s => taoZetaEulerApprox s N) taoZetaEulerLimit atTop
      taoZetaLowerDomain := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact taoZetaLowerDomain_isOpen]
  intro K hKU hK
  exact taoZetaEulerApprox_tendstoUniformlyOn_compact hK
    (fun s hs => (hKU hs).1) (fun s hs h => by
      have him := (hKU hs).2
      rw [h] at him
      norm_num at him)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerContinuation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem taoZetaEulerLimit_differentiableOn_upper :
    DifferentiableOn Complex taoZetaEulerLimit taoZetaUpperDomain := by
  have hF : ∀ᶠ N : Nat in atTop,
      DifferentiableOn Complex (fun s => taoZetaEulerApprox s N) taoZetaUpperDomain := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact taoZetaEulerApprox_differentiableOn_upper N hN
  exact taoZetaEulerApprox_tendstoLocallyUniformlyOn_upper.differentiableOn hF taoZetaUpperDomain_isOpen

theorem taoZetaEulerLimit_differentiableOn_lower :
    DifferentiableOn Complex taoZetaEulerLimit taoZetaLowerDomain := by
  have hF : ∀ᶠ N : Nat in atTop,
      DifferentiableOn Complex (fun s => taoZetaEulerApprox s N) taoZetaLowerDomain := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact taoZetaEulerApprox_differentiableOn_lower N hN
  exact taoZetaEulerApprox_tendstoLocallyUniformlyOn_lower.differentiableOn hF taoZetaLowerDomain_isOpen

theorem riemannZeta_differentiableOn_upper :
    DifferentiableOn Complex riemannZeta taoZetaUpperDomain := by
  intro s hs
  apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
  intro h
  have him := hs.2
  rw [h] at him
  norm_num at him

theorem riemannZeta_differentiableOn_lower :
    DifferentiableOn Complex riemannZeta taoZetaLowerDomain := by
  intro s hs
  apply (differentiableAt_riemannZeta ?_).differentiableWithinAt
  intro h
  have him := hs.2
  rw [h] at him
  norm_num at him

theorem taoZetaEulerLimit_eq_riemannZeta_upper {s : Complex} (hs : s ∈ taoZetaUpperDomain) :
    taoZetaEulerLimit s = riemannZeta s := by
  have hfa : AnalyticOnNhd Complex taoZetaEulerLimit taoZetaUpperDomain :=
    taoZetaEulerLimit_differentiableOn_upper.analyticOnNhd taoZetaUpperDomain_isOpen
  have hga : AnalyticOnNhd Complex riemannZeta taoZetaUpperDomain :=
    riemannZeta_differentiableOn_upper.analyticOnNhd taoZetaUpperDomain_isOpen
  let z₀ : Complex := 2 + Complex.I
  have hz₀ : z₀ ∈ taoZetaUpperDomain := by
    constructor <;> norm_num [z₀]
  let V : Set Complex := {z | 1 < z.re ∧ 0 < z.im}
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).and
      (isOpen_lt continuous_const Complex.continuous_im)
  have hVmem : V ∈ 𝓝 z₀ := hVopen.mem_nhds (by constructor <;> norm_num [V, z₀])
  have hevent : taoZetaEulerLimit =ᶠ[𝓝 z₀] riemannZeta := by
    filter_upwards [hVmem] with z hz
    exact taoZetaEulerLimit_eq_riemannZeta hz.1 (by
      intro h
      have him := hz.2
      rw [h] at him
      norm_num at him)
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga taoZetaUpperDomain_convex.isPreconnected
    hz₀ hevent hs

theorem taoZetaEulerLimit_eq_riemannZeta_lower {s : Complex} (hs : s ∈ taoZetaLowerDomain) :
    taoZetaEulerLimit s = riemannZeta s := by
  have hfa : AnalyticOnNhd Complex taoZetaEulerLimit taoZetaLowerDomain :=
    taoZetaEulerLimit_differentiableOn_lower.analyticOnNhd taoZetaLowerDomain_isOpen
  have hga : AnalyticOnNhd Complex riemannZeta taoZetaLowerDomain :=
    riemannZeta_differentiableOn_lower.analyticOnNhd taoZetaLowerDomain_isOpen
  let z₀ : Complex := 2 - Complex.I
  have hz₀ : z₀ ∈ taoZetaLowerDomain := by
    constructor <;> norm_num [z₀]
  let V : Set Complex := {z | 1 < z.re ∧ z.im < 0}
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).and
      (isOpen_lt Complex.continuous_im continuous_const)
  have hVmem : V ∈ 𝓝 z₀ := hVopen.mem_nhds (by constructor <;> norm_num [V, z₀])
  have hevent : taoZetaEulerLimit =ᶠ[𝓝 z₀] riemannZeta := by
    filter_upwards [hVmem] with z hz
    exact taoZetaEulerLimit_eq_riemannZeta hz.1 (by
      intro h
      have him := hz.2
      rw [h] at him
      norm_num at him)
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga taoZetaLowerDomain_convex.isPreconnected
    hz₀ hevent hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerCanonicalTruncation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The quantitative Euler truncation estimate for mathlib's canonical
`riemannZeta`, throughout the punctured right half-plane. -/
theorem riemannZeta_sub_taoZetaEulerApprox_bound {s : Complex}
    (hs : 0 < s.re) (him : s.im ≠ 0) (N : Nat) (hN : 1 ≤ N) :
    ‖riemannZeta s - taoZetaEulerApprox s N‖ ≤
      ‖s‖ * (N : Real) ^ (-s.re) * (1 + 1 / s.re) := by
  rcases lt_trichotomy s.im 0 with himneg | himzero | himpos
  · rw [← taoZetaEulerLimit_eq_riemannZeta_lower ⟨hs, himneg⟩]
    exact taoZetaEulerLimit_truncation_error hs (by
      intro hs1
      apply him
      rw [hs1]
      norm_num) N hN
  · exact False.elim (him himzero)
  · rw [← taoZetaEulerLimit_eq_riemannZeta_upper ⟨hs, himpos⟩]
    exact taoZetaEulerLimit_truncation_error hs (by
      intro hs1
      apply him
      rw [hs1]
      norm_num) N hN

/-- Tao's Euler--Maclaurin formula (Notes 2, equation (21)), now stated
directly for the canonical zeta function and with an explicit error. -/
theorem riemannZeta_euler_formula_bound {s : Complex}
    (hs : 0 < s.re) (him : s.im ≠ 0) (N : Nat) (hN : 1 ≤ N) :
    ‖riemannZeta s -
        ((∑ n ∈ Finset.Ico 1 N, (n : Complex) ^ (-s)) +
          (N : Complex) ^ (1 - s) / (s - 1))‖ ≤
      ‖s‖ * (N : Real) ^ (-s.re) * (1 + 1 / s.re) := by
  simpa only [taoZetaEulerApprox] using
    riemannZeta_sub_taoZetaEulerApprox_bound hs him N hN

/-- The same canonical truncation estimate in the real `(σ,t)` coordinates
consumed by the dyadic exponential-sum development. -/
theorem riemannZeta_euler_formula_bound_real (σ t : Real)
    (hσ : 0 < σ) (ht : t ≠ 0) (N : Nat) (hN : 1 ≤ N) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I) -
        ((∑ n ∈ Finset.Ico 1 N, taoZetaTerm σ t n) +
          (N : Complex) ^ (1 - ((σ : Complex) + (t : Complex) * Complex.I)) /
            (((σ : Complex) + (t : Complex) * Complex.I) - 1))‖ ≤
      ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (N : Real) ^ (-σ) * (1 + 1 / σ) := by
  let s : Complex := (σ : Complex) + (t : Complex) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hs : 0 < s.re := by simpa only [hsre] using hσ
  have him : s.im ≠ 0 := by simpa only [hsim] using ht
  have h := riemannZeta_euler_formula_bound hs him N hN
  simpa only [s, hsre, taoZetaTerm] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaDyadicCanonicalBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoZetaEulerCorrection_norm (σ t : Real) (N : Nat) (hN : 1 ≤ N) :
    ‖(N : Complex) ^ (1 - ((σ : Complex) + (t : Complex) * Complex.I)) /
        (((σ : Complex) + (t : Complex) * Complex.I) - 1)‖ =
      (N : Real) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ := by
  have hNpos : (0 : Real) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Complex.norm_div]
  change ‖(((N : Real) : Complex) ^
      (1 - ((σ : Complex) + (t : Complex) * Complex.I)))‖ /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ = _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
  simp

/-- Canonical zeta is bounded by a literal Dirichlet prefix, the explicit
Euler correction, and the explicit Euler remainder. -/
theorem riemannZeta_norm_le_partial_add_correction_add_error (σ t : Real)
    (hσ : 0 < σ) (ht : t ≠ 0) (N : Nat) (hN : 1 ≤ N) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      ‖∑ n ∈ Finset.Ico 1 N, taoZetaTerm σ t n‖ +
        (N : Real) ^ (1 - σ) /
          ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
        ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
          (N : Real) ^ (-σ) * (1 + 1 / σ) := by
  let s : Complex := (σ : Complex) + (t : Complex) * Complex.I
  let P : Complex := ∑ n ∈ Finset.Ico 1 N, taoZetaTerm σ t n
  let C : Complex :=
    (N : Complex) ^ (1 - s) / (s - 1)
  let E : Real := ‖s‖ * (N : Real) ^ (-σ) * (1 + 1 / σ)
  have hEuler : ‖riemannZeta s - (P + C)‖ ≤ E := by
    simpa only [s, P, C, E] using
      riemannZeta_euler_formula_bound_real σ t hσ ht N hN
  have hdecomp : riemannZeta s = (riemannZeta s - (P + C)) + (P + C) := by ring
  have hmain : ‖riemannZeta s‖ ≤ ‖P‖ + ‖C‖ + E := by
    rw [hdecomp]
    calc
      ‖(riemannZeta s - (P + C)) + (P + C)‖ ≤
          ‖riemannZeta s - (P + C)‖ + ‖P + C‖ := norm_add_le _ _
      _ ≤ E + (‖P‖ + ‖C‖) := add_le_add hEuler (norm_add_le _ _)
      _ = ‖P‖ + ‖C‖ + E := by ring
  have hC : ‖C‖ = (N : Real) ^ (1 - σ) / ‖s - 1‖ := by
    simpa only [C, s] using taoZetaEulerCorrection_norm σ t N hN
  simpa only [s, P, E, hC] using hmain

/-- The exact consumer joining the endpoint-driven mixed dyadic bound to the
canonical zeta function at the dyadic truncation `N = 2^J`. -/
theorem riemannZeta_norm_le_of_dyadic_endpoint (t σ : Real) (R J : Nat)
    (ht : t ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hR : 1 ≤ R) (hRJ : R ≤ J)
    (hT1 : 1 ≤ taoLogFrequency t)
    (hTop : (((2 ^ J : Nat) : Real)) ≤ taoLogFrequency t)
    (hWidthR : 1 - σ ≤
      taoExplicitDecayExponent (taoLogFrequency t) (((2 ^ R : Nat) : Real))) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (J : Real) * ((((2 ^ R : Nat) : Real)) ^ (1 - σ) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
      (((2 ^ J : Nat) : Real)) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
      ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (((2 ^ J : Nat) : Real)) ^ (-σ) * (1 + 1 / σ) := by
  have hN : 1 ≤ (2 ^ J : Nat) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero J (by norm_num))
  have hzeta := riemannZeta_norm_le_partial_add_correction_add_error σ t hσ0 ht
    (2 ^ J) hN
  have hpartial := taoFiniteDyadic_zeta_endpoint_conditions t σ R J ht hσ0.le hσ1
    hR hRJ hT1 hTop hWidthR
  exact hzeta.trans (add_le_add (add_le_add hpartial le_rfl) le_rfl)

end

end Erdos1212Kernel
end
