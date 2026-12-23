import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part006
import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part012
import Erdos1212Kernel.Part017
import Erdos1212Kernel.Part019
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/- Erdos1212Kernel.AlgebraicCorridorPrimeAsymptotics -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter Topology
open scoped BigOperators

theorem ell_div_L_tendsto :
    Tendsto (fun N : ℝ => ell N / L N) atTop atTop := by
  have hbase := (Real.tendsto_exp_div_pow_atTop 1).comp L_tendsto
  apply hbase.congr'
  filter_upwards [eventually_large_domain] with N hdom
  simp only [Function.comp_apply, pow_one,
    exp_L (zero_lt_one.trans_le hdom.2.1)]

theorem log_z_tendsto : Tendsto (fun N : ℝ => Real.log (z N)) atTop atTop := by
  have hscaled := ell_div_L_tendsto.const_mul_atTop
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  apply hscaled.congr'
  filter_upwards [eventually_large_domain] with N hdom
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  rw [log_z (zero_lt_one.trans hdom.1) hu]
  unfold u
  field_simp [show L N ≠ 0 by exact (zero_lt_one.trans_le hdom.2.2).ne']

theorem z_tendsto : Tendsto z atTop atTop := by
  have hexp := Real.tendsto_exp_atTop.comp log_z_tendsto
  apply hexp.congr'
  filter_upwards [eventually_large_domain] with N hdom
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  simp only [Function.comp_apply]
  rw [Real.exp_log (z_pos (zero_lt_one.trans hdom.1) hu)]

theorem floor_z_tendsto : Tendsto (fun N : ℝ => ⌊z N⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp z_tendsto

theorem floor_two_z_tendsto :
    Tendsto (fun N : ℝ => ⌊2 * z N⌋₊) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (z_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

theorem smallPrimePool_eq_primesLE_floor
    {N : ℝ} (hz : 0 ≤ z N) :
    smallPrimePool N = Nat.primesLE ⌊z N⌋₊ := by
  ext p
  rw [mem_smallPrimePool, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hpz⟩
    exact ⟨Nat.le_floor hpz, hp⟩
  · rintro ⟨hpz, hp⟩
    exact ⟨hp, (show (p : ℝ) ≤ (⌊z N⌋₊ : ℝ) by exact_mod_cast hpz).trans
      (Nat.floor_le hz)⟩

theorem smallPrimePool_eulerProduct_eq_mertensProd
    {N : ℝ} (hz : 0 ≤ z N) :
    corridorEulerProduct (smallPrimePool N) =
      Erdos696.Mertens.mertensProd ⌊z N⌋₊ := by
  unfold corridorEulerProduct Erdos696.Mertens.mertensProd
  rw [smallPrimePool_eq_primesLE_floor hz]
  congr 1
  ext p
  simp [Nat.mem_primesLE, and_comm]

theorem smallPrimePool_mertens_tendsto :
    Tendsto (fun N : ℝ => corridorEulerProduct (smallPrimePool N) *
      Real.log (⌊z N⌋₊ : ℕ)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hcomp := Erdos696.Mertens.mertens_equation_15.comp floor_z_tendsto
  apply hcomp.congr'
  filter_upwards [eventually_large_domain] with N hdom
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  simp only [Function.comp_apply]
  rw [smallPrimePool_eulerProduct_eq_mertensProd
    (z_pos (zero_lt_one.trans hdom.1) hu).le]

def corridorMertensLowerConstant : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant) / 2

theorem corridorMertensLowerConstant_pos :
    0 < corridorMertensLowerConstant := by
  unfold corridorMertensLowerConstant
  positivity

theorem eventually_smallPrimePool_eulerProduct_lower :
    ∀ᶠ N : ℝ in atTop,
      corridorMertensLowerConstant / Real.log (z N) ≤
        corridorEulerProduct (smallPrimePool N) := by
  have hhalf : corridorMertensLowerConstant <
      Real.exp (-Real.eulerMascheroniConstant) := by
    unfold corridorMertensLowerConstant
    nlinarith [Real.exp_pos (-Real.eulerMascheroniConstant)]
  have hmertens := smallPrimePool_mertens_tendsto.eventually
    (Ioi_mem_nhds hhalf)
  filter_upwards [hmertens, eventually_large_domain,
    z_tendsto.eventually_ge_atTop (3 : ℝ)] with N hm hdom hz3
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hzPos : 0 < z N := z_pos (zero_lt_one.trans hdom.1) hu
  have hfloorTwo : 2 ≤ ⌊z N⌋₊ := by
    apply (Nat.le_floor_iff hzPos.le).mpr
    norm_num
    linarith
  have hfloorPos : (0 : ℝ) < (⌊z N⌋₊ : ℕ) := by
    exact_mod_cast (show 0 < ⌊z N⌋₊ by omega)
  have hlogFloorLe : Real.log (⌊z N⌋₊ : ℕ) ≤ Real.log (z N) :=
    Real.log_le_log hfloorPos (Nat.floor_le hzPos.le)
  have hV := smallPrimePool_eulerProduct_nonneg N
  have hscaled : corridorMertensLowerConstant ≤
      corridorEulerProduct (smallPrimePool N) * Real.log (z N) := by
    calc
      corridorMertensLowerConstant ≤
          corridorEulerProduct (smallPrimePool N) *
            Real.log (⌊z N⌋₊ : ℕ) := hm.le
      _ ≤ corridorEulerProduct (smallPrimePool N) * Real.log (z N) :=
        mul_le_mul_of_nonneg_left hlogFloorLe hV
  have hlogzPos : 0 < Real.log (z N) := by
    rw [log_z (zero_lt_one.trans hdom.1) hu]
    exact div_pos (zero_lt_one.trans_le hdom.2.1) hu
  exact (div_le_iff₀ hlogzPos).mpr hscaled

theorem eventually_theta_error_le_quarter :
    ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ x / 4 := by
  obtain ⟨a, A, X₀, ha, hA, hX₀, herr⟩ :=
    exists_taoTheta_root_log_error
  have hdecay := (tendsto_iwaniecRootLogDecay ha).const_mul A
  simp only [mul_zero] at hdecay
  filter_upwards [eventually_ge_atTop X₀,
    hdecay.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
      with x hx hsmall
  have hxNonneg : 0 ≤ x := hX₀.trans hx |>.trans' (by norm_num)
  have hraw := herr x hx
  have hscaled := mul_le_mul_of_nonneg_left hsmall.le hxNonneg
  unfold iwaniecRootLogDecay at hsmall hscaled
  calc
    |Chebyshev.theta x - x| ≤
        A * x * Real.exp (-a * Real.sqrt (Real.log x)) := hraw
    _ = x * (A * Real.exp (-a * Real.sqrt (Real.log x))) := by ring
    _ ≤ x * (1 / 4 : ℝ) := hscaled
    _ = x / 4 := by ring

theorem eventually_theta_error_le_tenth :
    ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ x / 10 := by
  obtain ⟨a, A, X₀, ha, hA, hX₀, herr⟩ :=
    exists_taoTheta_root_log_error
  have hdecay := (tendsto_iwaniecRootLogDecay ha).const_mul A
  simp only [mul_zero] at hdecay
  filter_upwards [eventually_ge_atTop X₀,
    hdecay.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))]
      with x hx hsmall
  have hxNonneg : 0 ≤ x := by linarith [hX₀]
  have hraw := herr x hx
  have hscaled := mul_le_mul_of_nonneg_left hsmall.le hxNonneg
  unfold iwaniecRootLogDecay at hsmall hscaled
  calc
    |Chebyshev.theta x - x| ≤
        A * x * Real.exp (-a * Real.sqrt (Real.log x)) := hraw
    _ = x * (A * Real.exp (-a * Real.sqrt (Real.log x))) := by ring
    _ ≤ x * (1 / 10 : ℝ) := hscaled
    _ = x / 10 := by ring

theorem mediumPrimePool_eq_primesLE_sdiff
    {N : ℝ} (hz : 0 ≤ z N) :
    mediumPrimePool N =
      Nat.primesLE ⌊2 * z N⌋₊ \ Nat.primesLE ⌊z N⌋₊ := by
  ext q
  rw [mem_mediumPrimePool, Finset.mem_sdiff,
    Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨hq, hlow, hupp⟩
    refine ⟨⟨Nat.le_floor hupp, hq⟩, ?_⟩
    intro hsmall
    have hqz : (q : ℝ) ≤ z N :=
      (show (q : ℝ) ≤ (⌊z N⌋₊ : ℝ) by exact_mod_cast hsmall.1).trans
        (Nat.floor_le hz)
    linarith
  · rintro ⟨⟨hupp, hq⟩, hnotSmall⟩
    have huppR : (q : ℝ) ≤ 2 * z N :=
      (show (q : ℝ) ≤ (⌊2 * z N⌋₊ : ℝ) by exact_mod_cast hupp).trans
        (Nat.floor_le (by positivity))
    have hlow : z N < (q : ℝ) := by
      by_contra hnot
      have hqz : (q : ℝ) ≤ z N := le_of_not_gt hnot
      exact hnotSmall ⟨Nat.le_floor hqz, hq⟩
    exact ⟨hq, hlow, huppR⟩

def mediumPrimeLogMass (N : ℝ) : ℝ :=
  ∑ q ∈ mediumPrimePool N, Real.log q

theorem mediumPrimeLogMass_eq_theta_sub
    {N : ℝ} (hz : 0 ≤ z N) :
    mediumPrimeLogMass N =
      Chebyshev.theta (2 * z N) - Chebyshev.theta (z N) := by
  unfold mediumPrimeLogMass
  rw [mediumPrimePool_eq_primesLE_sdiff hz]
  have hsubset : Nat.primesLE ⌊z N⌋₊ ⊆
      Nat.primesLE ⌊2 * z N⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    apply Nat.le_floor
    calc
      (p : ℝ) ≤ (⌊z N⌋₊ : ℝ) := by exact_mod_cast hp.1
      _ ≤ z N := Nat.floor_le hz
      _ ≤ 2 * z N := by linarith
  rw [Finset.sum_sdiff_eq_sub hsubset,
    ← Chebyshev.theta_eq_sum_primesLE,
    ← Chebyshev.theta_eq_sum_primesLE]

theorem eventually_mediumPrimeLogMass_ge_quarter_z :
    ∀ᶠ N : ℝ in atTop, z N / 4 ≤ mediumPrimeLogMass N := by
  have hzErr := z_tendsto.eventually eventually_theta_error_le_quarter
  have htwoZ := z_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have htwoErr := htwoZ.eventually eventually_theta_error_le_quarter
  filter_upwards [eventually_large_domain, hzErr, htwoErr] with N hdom hzE htwoE
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hzPos : 0 < z N := z_pos (zero_lt_one.trans hdom.1) hu
  rw [abs_le] at hzE htwoE
  rw [mediumPrimeLogMass_eq_theta_sub hzPos.le]
  linarith

theorem eventually_mediumPrimeLogMass_ge_half_z :
    ∀ᶠ N : ℝ in atTop, z N / 2 ≤ mediumPrimeLogMass N := by
  have hzErr := z_tendsto.eventually eventually_theta_error_le_tenth
  have htwoZ := z_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have htwoErr := htwoZ.eventually eventually_theta_error_le_tenth
  filter_upwards [eventually_large_domain, hzErr, htwoErr] with N hdom hzE htwoE
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hzPos : 0 < z N := z_pos (zero_lt_one.trans hdom.1) hu
  rw [abs_le] at hzE htwoE
  rw [mediumPrimeLogMass_eq_theta_sub hzPos.le]
  linarith

theorem mediumPrimeLogMass_le_card_mul_log_two_z
    {N : ℝ} (hz : 0 < z N) :
    mediumPrimeLogMass N ≤
      ((mediumPrimePool N).card : ℝ) * Real.log (2 * z N) := by
  unfold mediumPrimeLogMass
  calc
    (∑ q ∈ mediumPrimePool N, Real.log q) ≤
        ∑ _q ∈ mediumPrimePool N, Real.log (2 * z N) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : (0 : ℝ) < q := by
        exact_mod_cast (prime_of_mem_mediumPrimePool hq).pos
      exact Real.log_le_log hqPos (mem_mediumPrimePool.mp hq).2.2
    _ = ((mediumPrimePool N).card : ℝ) * Real.log (2 * z N) := by
      simp

theorem mediumPrime_card_div_two_z_le_reciprocalMass
    {N : ℝ} (hz : 0 < z N) :
    ((mediumPrimePool N).card : ℝ) / (2 * z N) ≤
      mediumPrimeReciprocalMass N := by
  unfold mediumPrimeReciprocalMass
  rw [show ((mediumPrimePool N).card : ℝ) / (2 * z N) =
      ∑ _q ∈ mediumPrimePool N, (1 / (2 * z N) : ℝ) by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring]
  apply Finset.sum_le_sum
  intro q hq
  rw [← one_div]
  exact one_div_le_one_div_of_le
    (show (0 : ℝ) < q by exact_mod_cast (prime_of_mem_mediumPrimePool hq).pos)
    (mem_mediumPrimePool.mp hq).2.2

theorem mediumPrimeReciprocalMass_le_card_div_z
    {N : ℝ} (hz : 0 < z N) :
    mediumPrimeReciprocalMass N ≤
      ((mediumPrimePool N).card : ℝ) / z N := by
  unfold mediumPrimeReciprocalMass
  rw [show ((mediumPrimePool N).card : ℝ) / z N =
      ∑ _q ∈ mediumPrimePool N, (1 / z N : ℝ) by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring]
  apply Finset.sum_le_sum
  intro q hq
  rw [← one_div]
  exact one_div_le_one_div_of_le hz (mem_mediumPrimePool.mp hq).2.1.le

theorem card_mul_log_z_le_mediumPrimeLogMass
    {N : ℝ} (hz : 0 < z N) :
    ((mediumPrimePool N).card : ℝ) * Real.log (z N) ≤
      mediumPrimeLogMass N := by
  unfold mediumPrimeLogMass
  rw [show ((mediumPrimePool N).card : ℝ) * Real.log (z N) =
      ∑ _q ∈ mediumPrimePool N, Real.log (z N) by simp]
  apply Finset.sum_le_sum
  intro q hq
  exact Real.log_le_log hz (mem_mediumPrimePool.mp hq).2.1.le

theorem eventually_mediumPrimeReciprocalMass_upper :
    ∀ᶠ N : ℝ in atTop,
      mediumPrimeReciprocalMass N ≤ 3 / Real.log (z N) := by
  have htwoZ := z_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have htwoErr := htwoZ.eventually eventually_theta_error_le_quarter
  filter_upwards [eventually_large_domain, htwoErr,
    z_tendsto.eventually_ge_atTop (3 : ℝ)] with N hdom htheta hz3
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hzPos : 0 < z N := z_pos (zero_lt_one.trans hdom.1) hu
  have hlogzPos : 0 < Real.log (z N) := Real.log_pos (by linarith)
  have hmassCard := mediumPrimeReciprocalMass_le_card_div_z hzPos
  have hcardLog := card_mul_log_z_le_mediumPrimeLogMass hzPos
  have hlogTheta := mediumPrimeLogMass_eq_theta_sub hzPos.le
  have hthetaZNonneg := Chebyshev.theta_nonneg (z N)
  rw [abs_le] at htheta
  have hlogMassUpper : mediumPrimeLogMass N ≤ 3 * z N := by
    rw [hlogTheta]
    nlinarith
  have hcard : ((mediumPrimePool N).card : ℝ) ≤
      3 * z N / Real.log (z N) := by
    apply (le_div_iff₀ hlogzPos).mpr
    nlinarith
  have hzNonneg := hzPos.le
  calc
    mediumPrimeReciprocalMass N ≤
        ((mediumPrimePool N).card : ℝ) / z N := hmassCard
    _ ≤ (3 * z N / Real.log (z N)) / z N := by
      exact div_le_div_of_nonneg_right hcard hzNonneg
    _ = 3 / Real.log (z N) := by field_simp

theorem eventually_mediumPrimeReciprocalMass_le_quarter :
    ∀ᶠ N : ℝ in atTop,
      mediumPrimeReciprocalMass N ≤ 1 / 4 := by
  filter_upwards [eventually_mediumPrimeReciprocalMass_upper,
    log_z_tendsto.eventually_ge_atTop (12 : ℝ)] with N hmass hlog
  have hlogPos : 0 < Real.log (z N) := by linarith
  calc
    mediumPrimeReciprocalMass N ≤ 3 / Real.log (z N) := hmass
    _ ≤ 1 / 4 := (div_le_iff₀ hlogPos).mpr (by nlinarith)

theorem eventually_mediumPrimeReciprocalMass_lower :
    ∀ᶠ N : ℝ in atTop,
      (1 : ℝ) / (8 * Real.log (z N)) ≤ mediumPrimeReciprocalMass N := by
  filter_upwards [eventually_large_domain,
    eventually_mediumPrimeLogMass_ge_half_z,
    z_tendsto.eventually_ge_atTop (3 : ℝ)] with N hdom hlogMass hz3
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hzPos : 0 < z N := z_pos (zero_lt_one.trans hdom.1) hu
  have hlogzPos : 0 < Real.log (z N) := Real.log_pos (by linarith)
  have hlogTwoZPos : 0 < Real.log (2 * z N) :=
    Real.log_pos (by nlinarith)
  have hcardLog := mediumPrimeLogMass_le_card_mul_log_two_z hzPos
  have hcard : z N / (2 * Real.log (2 * z N)) ≤
      ((mediumPrimePool N).card : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hmass := mediumPrime_card_div_two_z_le_reciprocalMass hzPos
  have hbase : (1 : ℝ) / (4 * Real.log (2 * z N)) ≤
      mediumPrimeReciprocalMass N := by
    calc
      (1 : ℝ) / (4 * Real.log (2 * z N)) =
          (z N / (2 * Real.log (2 * z N))) / (2 * z N) := by
        field_simp
        ring
      _ ≤ ((mediumPrimePool N).card : ℝ) / (2 * z N) := by
        exact div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ mediumPrimeReciprocalMass N := hmass
  have hlogTwoZ : Real.log (2 * z N) ≤ 2 * Real.log (z N) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hzPos.ne']
    have hlogTwoLe := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ z N)
    linarith
  have hden : 4 * Real.log (2 * z N) ≤ 8 * Real.log (z N) := by
    nlinarith
  exact (one_div_le_one_div_of_le (by positivity) hden).trans hbase

theorem one_quarter_lt_corridorMertensLowerConstant :
    (1 / 4 : ℝ) < corridorMertensLowerConstant := by
  have hgamma : Real.eulerMascheroniConstant < Real.log 2 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by
      have hlog := Real.log_two_gt_d9
      norm_num at hlog ⊢
      linarith)
  have hexp := Real.exp_lt_exp.mpr (neg_lt_neg hgamma)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  unfold corridorMertensLowerConstant
  norm_num at hexp ⊢
  linarith

def corridorRoughDensityConstant : ℝ := 1 / 50

theorem corridorRoughDensityConstant_pos :
    0 < corridorRoughDensityConstant := by
  unfold corridorRoughDensityConstant
  norm_num

theorem eventually_bonferroni_coefficient_error_small :
    ∀ᶠ N : ℝ in atTop,
      2 * (ell N)⁻¹ ^ 200 ≤
        (1 : ℝ) / (400 * Real.log (z N) ^ 2) := by
  have hinv : Tendsto (fun N : ℝ => (ell N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ell_tendsto
  have hpow : Tendsto (fun N : ℝ => (ell N)⁻¹ ^ 198) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (198 : ℕ) ≠ 0)] using hinv.pow 198
  have hmargin : (0 : ℝ) < 1 / 800 := by norm_num
  filter_upwards [eventually_large_domain,
    hpow.eventually (Iio_mem_nhds hmargin)] with N hdom hsmall
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have huOne : 1 ≤ u N := by unfold u; nlinarith [hdom.2.2]
  have hlogz : Real.log (z N) = ell N / u N :=
    log_z (zero_lt_one.trans hdom.1) hu
  have hlogzPos : 0 < Real.log (z N) := by rw [hlogz]; positivity
  have hlogzLe : Real.log (z N) ≤ ell N := by
    rw [hlogz]
    exact (div_le_iff₀ hu).mpr (by nlinarith)
  have hlogSq := pow_le_pow_left₀ hlogzPos.le hlogzLe 2
  have heps : 0 ≤ (ell N)⁻¹ ^ 200 := by positivity
  have hprod := mul_le_mul_of_nonneg_left hlogSq heps
  have hid : (ell N)⁻¹ ^ 200 * ell N ^ 2 = (ell N)⁻¹ ^ 198 := by
    field_simp
  have hscaledSmall :
      2 * ((ell N)⁻¹ ^ 200 * Real.log (z N) ^ 2) ≤
        (1 : ℝ) / 400 := by
    rw [show (1 : ℝ) / 400 = 2 * ((1 : ℝ) / 800) by ring]
    gcongr
    calc
      (ell N)⁻¹ ^ 200 * Real.log (z N) ^ 2 ≤
          (ell N)⁻¹ ^ 200 * ell N ^ 2 := hprod
      _ = (ell N)⁻¹ ^ 198 := hid
      _ ≤ (1 : ℝ) / 800 := hsmall.le
  calc
    2 * (ell N)⁻¹ ^ 200 ≤
        ((1 : ℝ) / 400) / Real.log (z N) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hlogzPos)).mpr (by
        nlinarith [hscaledSmall])
    _ = (1 : ℝ) / (400 * Real.log (z N) ^ 2) := by ring

theorem eventually_corridorRoughDensity_lower :
    ∀ᶠ N : ℝ in atTop,
      corridorRoughDensityConstant / Real.log (z N) ^ 2 ≤
        (corridorEulerProduct (smallPrimePool N) - (ell N)⁻¹ ^ 200) *
            mediumPrimeReciprocalMass N -
          (corridorEulerProduct (smallPrimePool N) + (ell N)⁻¹ ^ 200) *
            (mediumPrimeReciprocalMass N ^ 2 / 2) := by
  filter_upwards [eventually_large_domain,
    eventually_smallPrimePool_eulerProduct_lower,
    eventually_mediumPrimeReciprocalMass_lower,
    eventually_mediumPrimeReciprocalMass_le_quarter,
    eventually_bonferroni_coefficient_error_small] with
      N hdom hVLower hSLower hSUpper hepsSmall
  let V := corridorEulerProduct (smallPrimePool N)
  let eps := (ell N)⁻¹ ^ 200
  let S := mediumPrimeReciprocalMass N
  let logz := Real.log (z N)
  have hu : 0 < u N := by unfold u; nlinarith [hdom.2.2]
  have hlogzPos : 0 < logz := by
    dsimp [logz]
    rw [log_z (zero_lt_one.trans hdom.1) hu]
    exact div_pos (zero_lt_one.trans_le hdom.2.1) hu
  have hV : 0 ≤ V := by
    dsimp [V]
    exact smallPrimePool_eulerProduct_nonneg N
  have hS : 0 ≤ S := by
    dsimp [S, mediumPrimeReciprocalMass]
    positivity
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hVQuarter : (1 : ℝ) / (4 * logz) ≤ V := by
    have hc : (1 / 4 : ℝ) ≤ corridorMertensLowerConstant :=
      one_quarter_lt_corridorMertensLowerConstant.le
    have hdiv := div_le_div_of_nonneg_right hc hlogzPos.le
    calc
      (1 : ℝ) / (4 * logz) = ((1 : ℝ) / 4) / logz := by ring
      _ ≤ corridorMertensLowerConstant / logz := hdiv
      _ ≤ V := hVLower
  have hVS : (1 : ℝ) / (32 * logz ^ 2) ≤ V * S := by
    have hmul := mul_le_mul hVQuarter hSLower
      (by positivity : 0 ≤ (1 : ℝ) / (8 * logz))
      (by positivity : 0 ≤ V)
    dsimp [logz, V, S] at hmul ⊢
    convert hmul using 1 <;> field_simp <;> ring
  have hSsq : S ^ 2 ≤ S / 4 := by
    change S ≤ 1 / 4 at hSUpper
    nlinarith [mul_le_mul_of_nonneg_left hSUpper hS]
  have hVmain : 3 * (V * S) / 4 ≤ V * (S - S ^ 2 / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hSsq hV]
  have hepsMain : eps * (S + S ^ 2 / 2) ≤ 2 * eps := by
    have hSOne : S ≤ 1 := by
      change S ≤ 1 / 4 at hSUpper
      linarith
    have hSsqOne : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg (S - 1)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show S + S ^ 2 / 2 ≤ 2 by nlinarith) heps]
  have hepsSmall' : 2 * eps ≤ (1 : ℝ) / (400 * logz ^ 2) := by
    convert hepsSmall using 1 <;>
      dsimp [eps, logz] <;> ring
  change ((1 : ℝ) / 50) / logz ^ 2 ≤
    (V - eps) * S - (V + eps) * (S ^ 2 / 2)
  have hVSmain : (3 : ℝ) / (128 * logz ^ 2) ≤ 3 * (V * S) / 4 := by
    calc
      (3 : ℝ) / (128 * logz ^ 2) =
          3 * ((1 : ℝ) / (32 * logz ^ 2)) / 4 := by ring
      _ ≤ 3 * (V * S) / 4 := by nlinarith
  calc
    ((1 : ℝ) / 50) / logz ^ 2 ≤
        (3 : ℝ) / (128 * logz ^ 2) -
          (1 : ℝ) / (400 * logz ^ 2) := by
      field_simp
      norm_num
    _ ≤ 3 * (V * S) / 4 - 2 * eps := sub_le_sub hVSmain hepsSmall'
    _ ≤ V * (S - S ^ 2 / 2) - eps * (S + S ^ 2 / 2) :=
      sub_le_sub hVmain hepsMain
    _ = (V - eps) * S - (V + eps) * (S ^ 2 / 2) := by ring

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorBonferroniCard -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

theorem powerset_filter_card_lt_le
    {α : Type*} [DecidableEq α] (Q : Finset α) (K : ℕ) :
    (Q.powerset.filter fun subset => subset.card < K).card ≤
      K * (Q.card + 1) ^ K := by
  classical
  rw [Finset.card_filter]
  have hregroup := Finset.sum_powerset_apply_card
    (fun k : ℕ => if k < K then 1 else 0) (x := Q)
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero] at hregroup
  rw [hregroup]
  calc
    (∑ k ∈ Finset.range (Q.card + 1),
        if k < K then Q.card.choose k else 0) ≤
      ∑ k ∈ Finset.range (Q.card + 1),
        if k < K then (Q.card + 1) ^ K else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hkK : k < K
      · simp only [hkK, if_true]
        exact (Nat.choose_le_pow Q.card k).trans
          ((Nat.pow_le_pow_left Q.card.le_succ k).trans
            (Nat.pow_le_pow_right (by omega : 0 < Q.card + 1) hkK.le))
      · simp [hkK]
    _ = ((Finset.range (Q.card + 1)).filter fun k => k < K).card *
        (Q.card + 1) ^ K := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ K * (Q.card + 1) ^ K := by
      apply Nat.mul_le_mul_right
      have hsub : ((Finset.range (Q.card + 1)).filter fun k => k < K) ⊆
          Finset.range K := by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_range.mpr hk.2
      simpa using Finset.card_le_card hsub

theorem rosserTruncatedSubsets_card_le (Q : Finset ℕ) (r : ℕ) :
    (rosserTruncatedSubsets Q r).card ≤
      (2 * r) * (Q.card + 1) ^ (2 * r) := by
  exact powerset_filter_card_lt_le Q (2 * r)

theorem corridorEvenTruncatedSubsets_card_le (Q : Finset ℕ) (r : ℕ) :
    (corridorEvenTruncatedSubsets Q r).card ≤
      (2 * r + 1) * (Q.card + 1) ^ (2 * r + 1) := by
  exact powerset_filter_card_lt_le Q (2 * r + 1)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBonferroniErrorScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

def bonferroniCutoff (N : ℝ) : ℕ := 2 * bonferroniRank N + 1

def corridorMediumFiniteError (N : ℝ) : ℝ :=
  ((mediumPrimePool N).card : ℝ) *
      ((rosserTruncatedSubsets
        (smallPrimePool N) (bonferroniRank N)).card : ℝ) +
    (((mediumPrimePool N).powersetCard 2).card : ℝ) *
      ((corridorEvenTruncatedSubsets
        (smallPrimePool N) (bonferroniRank N)).card : ℝ)

theorem eventually_smallPrimePool_card_add_one_le_three_z :
    ∀ᶠ N : ℝ in atTop,
      ((smallPrimePool N).card + 1 : ℕ) ≤ (3 * z N : ℝ) := by
  filter_upwards [eventually_large_domain,
    z_tendsto.eventually_ge_atTop (1 : ℝ)] with N hdom hzOne
  have hsubset : smallPrimePool N ⊆ iwaniecStrictPrimePool (z N + 1) :=
    Finset.filter_subset _ _
  have hcardSubset := Finset.card_le_card hsubset
  have hstrict := iwaniecStrictPrimePool_card_le
    (show 0 ≤ z N + 1 by linarith)
  have hcardR : ((smallPrimePool N).card : ℝ) ≤ z N + 1 := by
    have hcardCast : ((smallPrimePool N).card : ℝ) ≤
        ((iwaniecStrictPrimePool (z N + 1)).card : ℝ) := by
      exact_mod_cast hcardSubset
    exact hcardCast.trans hstrict
  push_cast
  linarith

theorem eventually_mediumPrimePool_card_le_three_z :
    ∀ᶠ N : ℝ in atTop,
      ((mediumPrimePool N).card : ℝ) ≤ 3 * z N := by
  filter_upwards [eventually_large_domain,
    z_tendsto.eventually_ge_atTop (1 : ℝ)] with N hdom hzOne
  have hsubset : mediumPrimePool N ⊆
      iwaniecStrictPrimePool (2 * z N + 1) := Finset.filter_subset _ _
  have hcardSubset := Finset.card_le_card hsubset
  have hstrict := iwaniecStrictPrimePool_card_le
    (show 0 ≤ 2 * z N + 1 by linarith)
  have hcardCast : ((mediumPrimePool N).card : ℝ) ≤
      ((iwaniecStrictPrimePool (2 * z N + 1)).card : ℝ) := by
    exact_mod_cast hcardSubset
  exact (hcardCast.trans hstrict).trans (by linarith)

theorem eventually_bonferroniCutoff_le_105_L :
    ∀ᶠ N : ℝ in atTop,
      (bonferroniCutoff N : ℝ) ≤ 105 * L N := by
  filter_upwards [eventually_large_domain] with N hdom
  have hceil : (Nat.ceil (50 * L N) : ℝ) ≤ 50 * L N + 1 :=
    (Nat.ceil_lt_add_one
      (mul_nonneg (by norm_num) (by linarith [hdom.2.2]))).le
  unfold bonferroniCutoff bonferroniRank
  push_cast
  nlinarith

theorem mediumPrimePair_card_le_square (N : ℝ) :
    (((mediumPrimePool N).powersetCard 2).card : ℝ) ≤
      ((mediumPrimePool N).card : ℝ) ^ 2 := by
  rw [Finset.card_powersetCard]
  exact_mod_cast Nat.choose_le_pow (mediumPrimePool N).card 2

theorem rosser_card_le_cutoff_power (N : ℝ) :
    ((rosserTruncatedSubsets
      (smallPrimePool N) (bonferroniRank N)).card : ℝ) ≤
      (bonferroniCutoff N : ℝ) *
        ((smallPrimePool N).card + 1 : ℕ) ^ bonferroniCutoff N := by
  have hbase := rosserTruncatedSubsets_card_le
    (smallPrimePool N) (bonferroniRank N)
  let A := (smallPrimePool N).card + 1
  let K₀ := 2 * bonferroniRank N
  let K := bonferroniCutoff N
  have hK : K₀ ≤ K := by dsimp [K₀, K, bonferroniCutoff]; omega
  have hA : 0 < A := by dsimp [A]; omega
  have hpow : A ^ K₀ ≤ A ^ K := Nat.pow_le_pow_right hA hK
  have hnat : K₀ * A ^ K₀ ≤ K * A ^ K :=
    Nat.mul_le_mul hK hpow
  exact_mod_cast hbase.trans hnat

theorem evenTruncated_card_le_cutoff_power (N : ℝ) :
    ((corridorEvenTruncatedSubsets
      (smallPrimePool N) (bonferroniRank N)).card : ℝ) ≤
      (bonferroniCutoff N : ℝ) *
        ((smallPrimePool N).card + 1 : ℕ) ^ bonferroniCutoff N := by
  exact_mod_cast corridorEvenTruncatedSubsets_card_le
    (smallPrimePool N) (bonferroniRank N)

theorem corridorMediumFiniteError_le_common (N : ℝ) :
    corridorMediumFiniteError N ≤
      (((mediumPrimePool N).card : ℝ) +
        ((mediumPrimePool N).card : ℝ) ^ 2) *
        (bonferroniCutoff N : ℝ) *
        (((smallPrimePool N).card + 1 : ℕ) : ℝ) ^ bonferroniCutoff N := by
  unfold corridorMediumFiniteError
  have hodd := rosser_card_le_cutoff_power N
  have heven := evenTruncated_card_le_cutoff_power N
  have hpair := mediumPrimePair_card_le_square N
  have hq : 0 ≤ ((mediumPrimePool N).card : ℝ) := by positivity
  have hp : 0 ≤ (((mediumPrimePool N).powersetCard 2).card : ℝ) := by positivity
  have hK : 0 ≤ (bonferroniCutoff N : ℝ) := by positivity
  have hA : 0 ≤ (((smallPrimePool N).card + 1 : ℕ) : ℝ) ^
      bonferroniCutoff N := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hodd hq,
    mul_le_mul_of_nonneg_left heven hp,
    mul_le_mul_of_nonneg_right hpair (mul_nonneg hK hA)]

theorem eventually_corridorMediumFiniteError_le_envelope :
    ∀ᶠ N : ℝ in atTop,
      corridorMediumFiniteError N ≤
        12 * z N ^ 2 * (105 * L N) *
          (3 * z N) ^ bonferroniCutoff N := by
  filter_upwards [eventually_large_domain,
    z_tendsto.eventually_ge_atTop (1 : ℝ),
    eventually_smallPrimePool_card_add_one_le_three_z,
    eventually_mediumPrimePool_card_le_three_z,
    eventually_bonferroniCutoff_le_105_L] with
      N hdom hzOne hsmall hmedium hK
  have hcommon := corridorMediumFiniteError_le_common N
  have hmediumNonneg : 0 ≤ ((mediumPrimePool N).card : ℝ) := by positivity
  have hzNonneg : 0 ≤ z N := by linarith
  have hsum : ((mediumPrimePool N).card : ℝ) +
      ((mediumPrimePool N).card : ℝ) ^ 2 ≤ 12 * z N ^ 2 := by
    have hsq := pow_le_pow_left₀ hmediumNonneg hmedium 2
    nlinarith [sq_nonneg (z N - 1)]
  have hpow : ((((smallPrimePool N).card + 1 : ℕ) : ℝ) ^
      bonferroniCutoff N) ≤ (3 * z N) ^ bonferroniCutoff N :=
    pow_le_pow_left₀ (by positivity) hsmall _
  have hleftNonneg : 0 ≤ ((mediumPrimePool N).card : ℝ) +
      ((mediumPrimePool N).card : ℝ) ^ 2 := by positivity
  have hrightNonneg : 0 ≤ 12 * z N ^ 2 := by positivity
  have hKNonneg : 0 ≤ (bonferroniCutoff N : ℝ) := by positivity
  have hKLNonneg : 0 ≤ 105 * L N := by nlinarith [hdom.2.2]
  have hprod :
      (((mediumPrimePool N).card : ℝ) +
        ((mediumPrimePool N).card : ℝ) ^ 2) *
          (bonferroniCutoff N : ℝ) ≤
        (12 * z N ^ 2) * (105 * L N) :=
    mul_le_mul hsum hK hKNonneg hrightNonneg
  exact hcommon.trans (mul_le_mul hprod hpow (by positivity)
    (mul_nonneg hrightNonneg hKLNonneg))

theorem eventually_corridorMediumFiniteError_le_exp_fifth :
    ∀ᶠ N : ℝ in atTop,
      corridorMediumFiniteError N ≤ Real.exp (ell N / 5) := by
  filter_upwards [eventually_large_domain,
    z_tendsto.eventually_ge_atTop (1 : ℝ),
    eventually_bonferroniCutoff_le_105_L,
    eventually_corridorMediumFiniteError_le_envelope,
    eventually_C_mul_L_pow_lt_ell 20000 1] with
      N hdom hzOne hK herror hLsmall
  have hNPos : 0 < N := zero_lt_one.trans hdom.1
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hLPos : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hu : 0 < u N := by unfold u; positivity
  have hzPos : 0 < z N := z_pos hNPos hu
  have hlogz : Real.log (z N) = ell N / u N := log_z hNPos hu
  have hlogzPos : 0 < Real.log (z N) := by rw [hlogz]; positivity
  have hLlogz : L N * Real.log (z N) = ell N / 1000 := by
    rw [hlogz]
    unfold u
    field_simp [hLPos.ne']
  have hlogzUpper : Real.log (z N) ≤ ell N / 1000 := by
    rw [hlogz]
    unfold u
    apply (div_le_iff₀ (by positivity : 0 < 1000 * L N)).mpr
    nlinarith
  have hlogThree : Real.log (3 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have hlogThreeZ : Real.log (3 * z N) ≤ 2 + Real.log (z N) := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hzPos.ne']
    linarith
  have hlogThreeZNonneg : 0 ≤ Real.log (3 * z N) :=
    Real.log_nonneg (by nlinarith)
  have hKlog : (bonferroniCutoff N : ℝ) * Real.log (3 * z N) ≤
      105 * L N * (2 + Real.log (z N)) :=
    mul_le_mul hK hlogThreeZ (by positivity) (by positivity)
  have hexponent : 1260 * L N + 2 * Real.log (z N) +
      (bonferroniCutoff N : ℝ) * Real.log (3 * z N) ≤ ell N / 5 := by
    have hLsmall' : 20000 * L N < ell N := by simpa using hLsmall
    nlinarith
  have hcoef : 1260 * L N ≤ Real.exp (1260 * L N) := by
    have h := Real.add_one_le_exp (1260 * L N)
    linarith
  have hzSq : z N ^ 2 = Real.exp (2 * Real.log (z N)) := by
    calc
      z N ^ 2 = Real.exp (Real.log (z N)) ^ 2 := by
        rw [Real.exp_log hzPos]
      _ = Real.exp ((2 : ℝ) * Real.log (z N)) :=
        (Real.exp_nat_mul (Real.log (z N)) 2).symm
  have hthreePow : (3 * z N) ^ bonferroniCutoff N =
      Real.exp ((bonferroniCutoff N : ℝ) * Real.log (3 * z N)) := by
    calc
      (3 * z N) ^ bonferroniCutoff N =
          Real.exp (Real.log (3 * z N)) ^ bonferroniCutoff N := by
        rw [Real.exp_log (by positivity : 0 < 3 * z N)]
      _ = _ := (Real.exp_nat_mul (Real.log (3 * z N))
        (bonferroniCutoff N)).symm
  calc
    corridorMediumFiniteError N ≤
        12 * z N ^ 2 * (105 * L N) *
          (3 * z N) ^ bonferroniCutoff N := herror
    _ = (1260 * L N) * z N ^ 2 *
          (3 * z N) ^ bonferroniCutoff N := by ring
    _ ≤ Real.exp (1260 * L N) * z N ^ 2 *
          (3 * z N) ^ bonferroniCutoff N := by
      gcongr
    _ = Real.exp (1260 * L N + 2 * Real.log (z N) +
          (bonferroniCutoff N : ℝ) * Real.log (3 * z N)) := by
      rw [hzSq, hthreePow, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (ell N / 5) := Real.exp_le_exp.mpr hexponent

theorem eventually_corridorMediumFiniteError_le_N_fifth :
    ∀ᶠ N : ℝ in atTop,
      corridorMediumFiniteError N ≤ N ^ (1 / 5 : ℝ) := by
  filter_upwards [eventually_large_domain,
    eventually_corridorMediumFiniteError_le_exp_fifth] with N hdom herror
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hdom.1)]
  simpa [ell, div_eq_mul_inv, mul_comm] using herror

theorem eventually_corridorMediumCandidates_card_suberror_lower :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), 0 < lower →
      (T : ℝ) *
          (corridorRoughDensityConstant / Real.log (z N) ^ 2) -
          N ^ (1 / 5 : ℝ) ≤
        ((corridorMediumWitnessCandidates (smallPrimePool N)
          (mediumPrimePool N) lower T).card : ℝ) := by
  filter_upwards [eventually_corridorMediumCandidates_main_lower,
    eventually_corridorRoughDensity_lower,
    eventually_corridorMediumFiniteError_le_N_fifth] with
      N hfinite hdensity herror
  intro lower T hlower
  have hfinite' := hfinite lower T hlower
  have hmain : (T : ℝ) *
      (corridorRoughDensityConstant / Real.log (z N) ^ 2) ≤
      (T : ℝ) *
        ((corridorEulerProduct (smallPrimePool N) - (ell N)⁻¹ ^ 200) *
            mediumPrimeReciprocalMass N -
          (corridorEulerProduct (smallPrimePool N) + (ell N)⁻¹ ^ 200) *
            (mediumPrimeReciprocalMass N ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg T)
  unfold corridorMediumFiniteError at herror
  ring_nf at hfinite' hmain ⊢
  linarith

theorem eventually_N_fifth_absorbed_by_rough_density :
    ∀ᶠ N : ℝ in atTop,
      4 * N ^ (1 / 5 : ℝ) ≤
        N ^ (9 / 10 : ℝ) *
          (corridorRoughDensityConstant / Real.log (z N) ^ 2) := by
  have hlittle := isLittleO_log_rpow_rpow_atTop 2
    (show (0 : ℝ) < 7 / 10 by norm_num)
  have heps : 0 < corridorRoughDensityConstant / 4 :=
    div_pos corridorRoughDensityConstant_pos (by norm_num)
  have hbound := hlittle.bound heps
  filter_upwards [eventually_large_domain,
    hbound, z_tendsto.eventually_ge_atTop (2 : ℝ)] with N hdom hboundN hzTwo
  have hNPos : 0 < N := zero_lt_one.trans hdom.1
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hLPos : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hu : 0 < u N := by unfold u; positivity
  have hlogz : Real.log (z N) = ell N / u N := log_z hNPos hu
  have hlogzPos : 0 < Real.log (z N) := by rw [hlogz]; positivity
  have hlogzLeEll : Real.log (z N) ≤ ell N := by
    rw [hlogz]
    apply (div_le_iff₀ hu).mpr
    have huOne : 1 ≤ u N := by unfold u; nlinarith [hdom.2.2]
    nlinarith
  have hlogSq : Real.log (z N) ^ 2 ≤ ell N ^ 2 :=
    pow_le_pow_left₀ hlogzPos.le hlogzLeEll 2
  have hbound' : ell N ^ 2 ≤
      (corridorRoughDensityConstant / 4) * N ^ (7 / 10 : ℝ) := by
    have hlogN : Real.log N = ell N := rfl
    rw [hlogN, Real.rpow_two] at hboundN
    have hleftNorm : ‖ell N ^ 2‖ = ell N ^ 2 :=
      Real.norm_of_nonneg (pow_nonneg hellPos.le 2)
    have hrightNorm : ‖N ^ (7 / 10 : ℝ)‖ = N ^ (7 / 10 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hNPos.le _)
    calc
      ell N ^ 2 = ‖ell N ^ 2‖ := hleftNorm.symm
      _ ≤ (corridorRoughDensityConstant / 4) *
          ‖N ^ (7 / 10 : ℝ)‖ := hboundN
      _ = (corridorRoughDensityConstant / 4) *
          N ^ (7 / 10 : ℝ) := by rw [hrightNorm]
  have hsmall : Real.log (z N) ^ 2 ≤
      (corridorRoughDensityConstant / 4) * N ^ (7 / 10 : ℝ) :=
    hlogSq.trans hbound'
  have hpowPos : 0 < N ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hNPos _
  have hscaled := mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hpowPos.le)
  have hpowers : N ^ (1 / 5 : ℝ) * N ^ (7 / 10 : ℝ) =
      N ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hNPos]
    norm_num
  have hcross : 4 * N ^ (1 / 5 : ℝ) * Real.log (z N) ^ 2 ≤
      N ^ (9 / 10 : ℝ) * corridorRoughDensityConstant := by
    calc
      4 * N ^ (1 / 5 : ℝ) * Real.log (z N) ^ 2 ≤
          4 * N ^ (1 / 5 : ℝ) *
            ((corridorRoughDensityConstant / 4) * N ^ (7 / 10 : ℝ)) := hscaled
      _ = N ^ (9 / 10 : ℝ) * corridorRoughDensityConstant := by
        rw [← hpowers]
        ring
  calc
    4 * N ^ (1 / 5 : ℝ) ≤
        (N ^ (9 / 10 : ℝ) * corridorRoughDensityConstant) /
          Real.log (z N) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hlogzPos)).mpr hcross
    _ = N ^ (9 / 10 : ℝ) *
        (corridorRoughDensityConstant / Real.log (z N) ^ 2) := by ring

theorem eventually_corridorMediumCandidates_card_half_main_lower :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), 0 < lower →
      N ^ (9 / 10 : ℝ) ≤ 2 * (T : ℝ) →
      (T : ℝ) *
          (corridorRoughDensityConstant /
            (2 * Real.log (z N) ^ 2)) ≤
        ((corridorMediumWitnessCandidates (smallPrimePool N)
          (mediumPrimePool N) lower T).card : ℝ) := by
  filter_upwards [eventually_corridorMediumCandidates_card_suberror_lower,
    eventually_N_fifth_absorbed_by_rough_density,
    eventually_large_domain] with N hcount habsorb hdom
  intro lower T hlower hT
  have hcount' := hcount lower T hlower
  have hdensityNonneg : 0 ≤ corridorRoughDensityConstant /
      Real.log (z N) ^ 2 :=
    div_nonneg corridorRoughDensityConstant_pos.le (sq_nonneg _)
  have hTmain := mul_le_mul_of_nonneg_right hT hdensityNonneg
  have habsorbT : 2 * N ^ (1 / 5 : ℝ) ≤
      (T : ℝ) * (corridorRoughDensityConstant / Real.log (z N) ^ 2) :=
    by nlinarith
  calc
    (T : ℝ) * (corridorRoughDensityConstant /
        (2 * Real.log (z N) ^ 2)) =
      ((T : ℝ) * (corridorRoughDensityConstant /
        Real.log (z N) ^ 2)) / 2 := by ring
    _ ≤ (T : ℝ) * (corridorRoughDensityConstant /
        Real.log (z N) ^ 2) - N ^ (1 / 5 : ℝ) := by
      linarith
    _ ≤ ((corridorMediumWitnessCandidates (smallPrimePool N)
          (mediumPrimePool N) lower T).card : ℝ) := hcount'

theorem one_div_two_hundred_lt_corridorRoughDensityConstant :
    (1 / 200 : ℝ) < corridorRoughDensityConstant := by
  unfold corridorRoughDensityConstant
  norm_num

theorem eventually_rows_le_band_mul_rough_density :
    ∀ᶠ N : ℝ in atTop,
      (rows N : ℝ) ≤ (band N : ℝ) *
        (corridorRoughDensityConstant /
          (2 * Real.log (z N) ^ 2)) := by
  filter_upwards [eventually_large_domain] with N hdom
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hLPos : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hu : 0 < u N := by unfold u; positivity
  have hrows := (rows_bounds hdom.2.2).2
  have hband : 10000 * ell N ^ 2 ≤ (band N : ℝ) := by
    exact Nat.le_ceil _
  have hc : (1 / 200 : ℝ) ≤ corridorRoughDensityConstant :=
    one_div_two_hundred_lt_corridorRoughDensityConstant.le
  have hprod : 50 * ell N ^ 2 ≤
      (band N : ℝ) * corridorRoughDensityConstant := by
    have hmul := mul_le_mul hband hc (by norm_num) (by positivity)
    nlinarith
  have hlogz : Real.log (z N) = ell N / u N :=
    log_z (zero_lt_one.trans hdom.1) hu
  have hlogzPos : 0 < Real.log (z N) := by rw [hlogz]; positivity
  have hid : 25 * u N ^ 2 * (2 * Real.log (z N) ^ 2) =
      50 * ell N ^ 2 := by
    rw [hlogz]
    field_simp
    ring
  have hlower : 25 * u N ^ 2 ≤
      (band N : ℝ) * corridorRoughDensityConstant /
        (2 * Real.log (z N) ^ 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hid]
    exact hprod
  have hrowScale : (rows N : ℝ) ≤ 25 * u N ^ 2 := by
    unfold u
    nlinarith [sq_nonneg (L N)]
  calc
    (rows N : ℝ) ≤ 25 * u N ^ 2 := hrowScale
    _ ≤ (band N : ℝ) * corridorRoughDensityConstant /
        (2 * Real.log (z N) ^ 2) := hlower
    _ = (band N : ℝ) *
        (corridorRoughDensityConstant /
          (2 * Real.log (z N) ^ 2)) := by ring

theorem eventually_two_band_le_N_nine_tenths :
    ∀ᶠ N : ℝ in atTop,
      (2 * band N : ℕ) ≤ N ^ (9 / 10 : ℝ) := by
  have hlittle := isLittleO_log_rpow_rpow_atTop 2
    (show (0 : ℝ) < 9 / 10 by norm_num)
  have heps : (0 : ℝ) < 1 / 20002 := by norm_num
  have hbound := hlittle.bound heps
  filter_upwards [eventually_large_domain, hbound] with N hdom hboundN
  have hNPos : 0 < N := zero_lt_one.trans hdom.1
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hceil : (band N : ℝ) ≤ 10000 * ell N ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 * ell N ^ 2)).le
  have hband : (2 * band N : ℕ) ≤ (20002 : ℝ) * ell N ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (ell N - 1)]
  have hbound' : ell N ^ 2 ≤ (1 / 20002 : ℝ) * N ^ (9 / 10 : ℝ) := by
    rw [show Real.log N = ell N by rfl, Real.rpow_two] at hboundN
    have hleftNorm : ‖ell N ^ 2‖ = ell N ^ 2 :=
      Real.norm_of_nonneg (pow_nonneg hellPos.le 2)
    have hrightNorm : ‖N ^ (9 / 10 : ℝ)‖ = N ^ (9 / 10 : ℝ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hNPos.le _)
    calc
      ell N ^ 2 = ‖ell N ^ 2‖ := hleftNorm.symm
      _ ≤ (1 / 20002 : ℝ) * ‖N ^ (9 / 10 : ℝ)‖ := hboundN
      _ = (1 / 20002 : ℝ) * N ^ (9 / 10 : ℝ) := by rw [hrightNorm]
  calc
    ((2 * band N : ℕ) : ℝ) ≤ 20002 * ell N ^ 2 := hband
    _ ≤ 20002 * ((1 / 20002 : ℝ) * N ^ (9 / 10 : ℝ)) := by
      gcongr
    _ = N ^ (9 / 10 : ℝ) := by ring

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorRoughBand -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
The real-cutoff roughness and short-band argument of Sections 1 and 3,
consumed by the distinct-divisor step in Lemma 4.2 of the published paper.
No assertion about how many rough composites exist is made in this module.
-/

/-- The paper's literal real-cutoff roughness convention: every prime factor exceeds z. -/
def CorridorRough (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)

/-- A common prime would divide a positive difference smaller than the roughness cutoff. -/
theorem corridorRough_coprime_of_dist_lt {z : ℝ} {a b : ℕ}
    (ha : CorridorRough z a) (hab : a ≠ b)
    (hdist : (Nat.dist a b : ℝ) < z) : a.Coprime b := by
  by_contra hcoprime
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcoprime
  have hpd : p ∣ Nat.dist a b := by
    unfold Nat.dist
    exact dvd_add (Nat.dvd_sub hpa hpb) (Nat.dvd_sub hpb hpa)
  have hpdist : (p : ℝ) ≤ (Nat.dist a b : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.dist_pos_of_ne hab) hpd
  exact (not_lt_of_ge (hpdist.trans hdist.le)) (ha p hp hpa)

/-- Lemma 3.2: the actual B consecutive integers are indexed by [lower, lower+B). -/
theorem corridorRough_coprime_of_mem_block {z : ℝ} {lower B a b : ℕ}
    (ha : CorridorRough z a) (hab : a ≠ b)
    (haL : lower ≤ a) (haU : a < lower + B)
    (hbL : lower ≤ b) (hbU : b < lower + B)
    (hB : (B : ℝ) < z) : a.Coprime b := by
  apply corridorRough_coprime_of_dist_lt ha hab
  have hdist : Nat.dist a b < B := by
    rcases le_total a b with hab' | hba'
    · rw [Nat.dist_eq_sub_of_le hab']
      omega
    · rw [Nat.dist_eq_sub_of_le_right hba']
      omega
  exact (by exact_mod_cast hdist : (Nat.dist a b : ℝ) < (B : ℝ)).trans hB

/-- A selected family of distinct rough rows in the same short band is pairwise coprime. -/
theorem corridorRough_rows_pairwise_coprime {ι : Type*} {z : ℝ} {lower B : ℕ}
    (row : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z) : Pairwise (fun i j => (row i).Coprime (row j)) := by
  intro i j hij
  exact corridorRough_coprime_of_mem_block (hrough i)
    (fun heq => hij (hrow heq)) (hband i).1 (hband i).2
    (hband j).1 (hband j).2 hB

/-- Lemma 4.2: choosing one prime factor on each row gives genuinely distinct primes. -/
theorem corridorRough_selected_primes_injective {ι : Type*} {z : ℝ} {lower B : ℕ}
    (row prime : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z)
    (hprime : ∀ i, (prime i).Prime) (hdiv : ∀ i, prime i ∣ row i) :
    Function.Injective prime := by
  intro i j heq
  by_contra hij
  have hcoprime := corridorRough_rows_pairwise_coprime row hrow hrough hband hB hij
  have hdj : prime i ∣ row j := by simpa only [heq] using hdiv j
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨prime i, hprime i, hdiv i, hdj⟩) hcoprime

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBlockSelection -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

def corridorBlockIndex (lower B n : ℕ) : ℕ := (n - lower) / B

noncomputable def corridorRoughCompositeCandidates
    (z : ℝ) (lower T : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.range T).image (fun i => lower + i)).filter
    (fun n => Composite n ∧ CorridorRough z n)

theorem mem_corridorRoughCompositeCandidates
    {z : ℝ} {lower T n : ℕ} :
    n ∈ corridorRoughCompositeCandidates z lower T ↔
      lower ≤ n ∧ n < lower + T ∧ Composite n ∧ CorridorRough z n := by
  classical
  simp only [corridorRoughCompositeCandidates, Finset.mem_filter,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hcomp, hrough⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _, hcomp, hrough⟩
  · rintro ⟨hnLower, hnUpper, hcomp, hrough⟩
    refine ⟨?_, hcomp, hrough⟩
    have hi : n - lower < T := by omega
    exact ⟨n - lower, hi, by omega⟩

/-- Exact finite averaging step behind Lemma 3.2.  The input set is the
candidate set after the terminal incomplete block has been removed. -/
theorem exists_corridor_dense_block_rows
    {lower T B r : ℕ} (candidates : Finset ℕ)
    (hB : 0 < B) (hblocks : 0 < T / B)
    (hrange : ∀ n ∈ candidates,
      lower ≤ n ∧ n < lower + (T / B) * B)
    (hcount : (T / B) * r ≤ candidates.card) :
    ∃ blockIndex : ℕ, blockIndex < T / B ∧
      ∃ row : Fin r → ℕ,
        Function.Injective row ∧
        (∀ i, row i ∈ candidates) ∧
        (∀ i, lower + blockIndex * B ≤ row i ∧
          row i < lower + (blockIndex + 1) * B) := by
  classical
  let blocks := Finset.range (T / B)
  let bucket : ℕ → ℕ := corridorBlockIndex lower B
  have hmaps : ∀ n ∈ candidates, bucket n ∈ blocks := by
    intro n hn
    have hnRange := hrange n hn
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hB).2
    omega
  have hblocksNonempty : blocks.Nonempty := by
    refine ⟨0, ?_⟩
    simp [blocks, hblocks]
  have hcount' : blocks.card * r ≤ candidates.card := by
    simpa [blocks] using hcount
  obtain ⟨j, hj, hjcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := candidates) (t := blocks) (f := bucket)
      hmaps hblocksNonempty hcount'
  let fiber := candidates.filter (fun n => bucket n = j)
  let row : Fin r → ℕ := fiber.orderEmbOfCardLe hjcard
  have hrowMem : ∀ i, row i ∈ fiber := by
    intro i
    exact Finset.orderEmbOfCardLe_mem fiber hjcard i
  refine ⟨j, Finset.mem_range.mp hj, row, (fiber.orderEmbOfCardLe hjcard).injective,
    ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (hrowMem i)).1
  · intro i
    have hiFiber := Finset.mem_filter.mp (hrowMem i)
    have hiRange := hrange (row i) hiFiber.1
    have hquot : (row i - lower) / B = j := by
      simpa [bucket, corridorBlockIndex] using hiFiber.2
    have hmod := Nat.mod_lt (row i - lower) hB
    have hdecomp := Nat.mod_add_div (row i - lower) B
    rw [hquot, Nat.mul_comm B j] at hdecomp
    have hjmul : (j + 1) * B = j * B + B := by ring
    rw [hjmul]
    constructor <;> omega

/-- Lemma 3.2's exact finite averaging consumer, after the rough-composite
count has been supplied on the union of full blocks. -/
theorem exists_corridor_rough_composite_block_rows
    {z : ℝ} {lower T B r : ℕ}
    (hB : 0 < B) (hblocks : 0 < T / B)
    (hcount : (T / B) * r ≤
      (corridorRoughCompositeCandidates z lower ((T / B) * B)).card) :
    ∃ blockLower : ℕ, ∃ row : Fin r → ℕ,
      Function.Injective row ∧
      (lower ≤ blockLower ∧ blockLower + B ≤ lower + T) ∧
      (∀ i, blockLower ≤ row i ∧ row i < blockLower + B) ∧
      (∀ i, Composite (row i)) ∧
      (∀ i, CorridorRough z (row i)) := by
  let candidates := corridorRoughCompositeCandidates z lower ((T / B) * B)
  have hrange : ∀ n ∈ candidates,
      lower ≤ n ∧ n < lower + (T / B) * B := by
    intro n hn
    have hspec := mem_corridorRoughCompositeCandidates.mp hn
    exact ⟨hspec.1, hspec.2.1⟩
  obtain ⟨j, hj, row, hrow, hrowMem, hrowBlock⟩ :=
    exists_corridor_dense_block_rows candidates hB hblocks hrange hcount
  let blockLower := lower + j * B
  have hband : ∀ i, blockLower ≤ row i ∧ row i < blockLower + B := by
    intro i
    have hi := hrowBlock i
    dsimp [blockLower]
    have hmul : (j + 1) * B = j * B + B := by ring
    rw [hmul] at hi
    omega
  have hblockRange : lower ≤ blockLower ∧ blockLower + B ≤ lower + T := by
    dsimp [blockLower]
    constructor
    · omega
    · have hjNext : j + 1 ≤ T / B := by omega
      have hmul := Nat.mul_le_mul_right B hjNext
      have hfullLe : (T / B) * B ≤ T := Nat.div_mul_le_self T B
      have hjmul : (j + 1) * B = j * B + B := by ring
      rw [hjmul] at hmul
      omega
  have hcomp : ∀ i, Composite (row i) := by
    intro i
    exact (mem_corridorRoughCompositeCandidates.mp (hrowMem i)).2.2.1
  have hrough : ∀ i, CorridorRough z (row i) := by
    intro i
    exact (mem_corridorRoughCompositeCandidates.mp (hrowMem i)).2.2.2
  exact ⟨blockLower, row, hrow, hblockRange, hband, hcomp, hrough⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorRoughCompositeCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

theorem mem_corridorMediumWitnessCandidates
    {N : ℝ} {lower T n : ℕ} :
    n ∈ corridorMediumWitnessCandidates
        (smallPrimePool N) (mediumPrimePool N) lower T ↔
      lower ≤ n ∧ n < lower + T ∧
        corridorAvoidsPrimeState (smallPrimePool N) n ∧
        ∃ q ∈ mediumPrimePool N, q ∣ n := by
  classical
  unfold corridorMediumWitnessCandidates
  rw [corridorInterval_eq_Ico]
  simp only [Finset.mem_filter, Finset.mem_Ico]
  aesop

theorem mediumWitness_corridorRough
    {N : ℝ} {n : ℕ}
    (havoid : corridorAvoidsPrimeState (smallPrimePool N) n) :
    CorridorRough (z N) n := by
  intro p hp hpn
  by_contra hnot
  have hpz : (p : ℝ) ≤ z N := le_of_not_gt hnot
  exact havoid p (mem_smallPrimePool.mpr ⟨hp, hpz⟩) hpn

theorem mediumWitness_composite
    {N : ℝ} {lower n q : ℕ}
    (hlower : (2 * z N : ℝ) < lower) (hnLower : lower ≤ n)
    (hq : q ∈ mediumPrimePool N) (hqn : q ∣ n) : Composite n := by
  have hqLtR : (q : ℝ) < n :=
    (mem_mediumPrimePool.mp hq).2.2.trans_lt
      (hlower.trans_le (by exact_mod_cast hnLower))
  have hqLt : q < n := by exact_mod_cast hqLtR
  obtain ⟨b, hnb⟩ := hqn
  refine ⟨q, b, (prime_of_mem_mediumPrimePool hq).one_lt, ?_, hnb⟩
  by_contra hb
  have hbLe : b ≤ 1 := Nat.le_of_not_gt hb
  interval_cases b <;> simp_all

theorem mediumWitnessCandidates_subset_roughComposite
    {N : ℝ} {lower T : ℕ} (hlower : (2 * z N : ℝ) < lower) :
    corridorMediumWitnessCandidates
        (smallPrimePool N) (mediumPrimePool N) lower T ⊆
      corridorRoughCompositeCandidates (z N) lower T := by
  intro n hn
  obtain ⟨hnLower, hnUpper, havoid, q, hq, hqn⟩ :=
    mem_corridorMediumWitnessCandidates.mp hn
  apply mem_corridorRoughCompositeCandidates.mpr
  exact ⟨hnLower, hnUpper,
    mediumWitness_composite hlower hnLower hq hqn,
    mediumWitness_corridorRough havoid⟩

theorem eventually_corridorRoughCompositeCandidates_card_lower :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), 0 < lower →
      (2 * z N : ℝ) < lower → N ^ (9 / 10 : ℝ) ≤ 2 * (T : ℝ) →
      (T : ℝ) *
          (corridorRoughDensityConstant /
            (2 * Real.log (z N) ^ 2)) ≤
        ((corridorRoughCompositeCandidates (z N) lower T).card : ℝ) := by
  filter_upwards [eventually_corridorMediumCandidates_card_half_main_lower]
      with N hcount
  intro lower T hlower hfar hT
  have hlowerCount := hcount lower T hlower hT
  have hsubset := mediumWitnessCandidates_subset_roughComposite
    (N := N) (T := T) hfar
  exact hlowerCount.trans (by exact_mod_cast Finset.card_le_card hsubset)

theorem eventually_corridorRoughCompositeCandidates_paper_lower :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), 0 < lower →
      (2 * z N : ℝ) < lower → N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
      (T : ℝ) / (100 * Real.log (z N) ^ 2) ≤
        ((corridorRoughCompositeCandidates (z N) lower T).card : ℝ) := by
  filter_upwards [eventually_corridorRoughCompositeCandidates_card_lower]
      with N hcount
  intro lower T hlower hfar hT
  have hTtwo : N ^ (9 / 10 : ℝ) ≤ 2 * (T : ℝ) := by
    have hTNonneg : 0 ≤ (T : ℝ) := by positivity
    linarith
  convert hcount lower T hlower hfar hTtwo using 1 <;>
    simp [corridorRoughDensityConstant] <;> ring

/-- Lemmas 3.1 and 3.2 composed at the paper's actual scale: every sufficiently
large full-block interval of length at least `N^(9/10)` contains one band of
`rows N` distinct composite `z N`-rough ordinates. -/
theorem eventually_exists_corridor_rough_composite_block_rows_at_scale :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), 0 < lower →
      (2 * z N : ℝ) < lower → 0 < T / band N →
      N ^ (9 / 10 : ℝ) ≤
        2 * (((T / band N) * band N : ℕ) : ℝ) →
      ∃ blockLower : ℕ, ∃ row : Fin (rows N) → ℕ,
        Function.Injective row ∧
        (lower ≤ blockLower ∧ blockLower + band N ≤ lower + T) ∧
        (∀ i, blockLower ≤ row i ∧ row i < blockLower + band N) ∧
        (∀ i, Composite (row i)) ∧
        (∀ i, CorridorRough (z N) (row i)) := by
  filter_upwards [eventually_large_domain,
    eventually_corridorRoughCompositeCandidates_card_lower,
    eventually_rows_le_band_mul_rough_density] with
      N hdom hcount hrowDensity
  intro lower T hlower hfar hblocks hfull
  have hBReal : 0 < (band N : ℝ) := by
    have hceil : 10000 * ell N ^ 2 ≤ (band N : ℝ) := Nat.le_ceil _
    have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
    have : 0 < 10000 * ell N ^ 2 := by positivity
    linarith
  have hB : 0 < band N := by exact_mod_cast hBReal
  have hcandidate := hcount lower ((T / band N) * band N)
    hlower hfar hfull
  have hblocksNonneg : 0 ≤ ((T / band N : ℕ) : ℝ) := by positivity
  have hscaledRows := mul_le_mul_of_nonneg_left hrowDensity hblocksNonneg
  have hreal : (((T / band N) * rows N : ℕ) : ℝ) ≤
      ((corridorRoughCompositeCandidates (z N) lower
        ((T / band N) * band N)).card : ℝ) := by
    push_cast
    exact hscaledRows.trans (by
      simpa [mul_assoc] using hcandidate)
  have hnat : (T / band N) * rows N ≤
      (corridorRoughCompositeCandidates (z N) lower
        ((T / band N) * band N)).card := by
    exact_mod_cast hreal
  exact exists_corridor_rough_composite_block_rows
    hB hblocks hnat

/-- Literal Lemma 3.2 for an arbitrary interval of paper length.  The final
incomplete `band N` block is removed inside the proof. -/
theorem eventually_exists_corridor_band_rows_in_interval :
    ∀ᶠ N : ℝ in atTop, ∀ (lower T : ℕ), 0 < lower →
      (2 * z N : ℝ) < lower → N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
      ∃ blockLower : ℕ, ∃ row : Fin (rows N) → ℕ,
        Function.Injective row ∧
        (lower ≤ blockLower ∧ blockLower + band N ≤ lower + T) ∧
        (∀ i, blockLower ≤ row i ∧ row i < blockLower + band N) ∧
        (∀ i, Composite (row i)) ∧
        (∀ i, CorridorRough (z N) (row i)) := by
  filter_upwards [eventually_large_domain,
    eventually_two_band_le_N_nine_tenths,
    eventually_exists_corridor_rough_composite_block_rows_at_scale] with
      N hdom hbandSmall hblocksTheorem
  intro lower T hlower hfar hT
  have hBReal : 0 < (band N : ℝ) := by
    have hceil : 10000 * ell N ^ 2 ≤ (band N : ℝ) := Nat.le_ceil _
    have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
    have : 0 < 10000 * ell N ^ 2 := by positivity
    linarith
  have hB : 0 < band N := by exact_mod_cast hBReal
  have htwoBReal : ((2 * band N : ℕ) : ℝ) ≤ (T : ℝ) :=
    hbandSmall.trans hT
  have htwoB : 2 * band N ≤ T := by exact_mod_cast htwoBReal
  have hblocks : 0 < T / band N :=
    Nat.div_pos (by omega) hB
  have hrem := Nat.mod_lt T hB
  have hdecomp := Nat.mod_add_div T (band N)
  rw [Nat.mul_comm (band N) (T / band N)] at hdecomp
  have hfullNat : T ≤ 2 * ((T / band N) * band N) := by omega
  have hfullReal : (T : ℝ) ≤
      2 * (((T / band N) * band N : ℕ) : ℝ) := by
    exact_mod_cast hfullNat
  exact hblocksTheorem lower T hlower hfar hblocks (hT.trans hfullReal)

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.IwaniecThresholdLayer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Exact first-failure layer of the original skip/select tree.
The last selected factor fails the rule; all earlier selections pass.
The full unused suffix Euler product is retained at that last factor. -/
def iwaniecThresholdLayer {α : Type*} (restriction : List α → α → Bool) (w : α → Real) :
    List α → List α → Nat → Real
  | _, [], _ => 0
  | _, _ :: _, 0 => 0
  | selected, p :: tail, k + 1 =>
      iwaniecThresholdLayer restriction w selected tail (k + 1) +
        if Even selected.length ∨ restriction selected p then
          |w p| * iwaniecThresholdLayer restriction w (selected ++ [p]) tail k
        else if k = 0 then |w p| * |iwaniecListEulerProduct w tail| else 0

@[simp] theorem iwaniecThresholdLayer_zero {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) :
    iwaniecThresholdLayer restriction w selected tail 0 = 0 := by cases tail <;> rfl

@[simp] theorem iwaniecThresholdLayer_nil {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected : List α) (k : Nat) :
    iwaniecThresholdLayer restriction w selected [] k = 0 := rfl

theorem iwaniecThresholdLayer_nonneg {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (k : Nat) :
    0 ≤ iwaniecThresholdLayer restriction w selected tail k := by
  induction tail generalizing selected k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [iwaniecThresholdLayer]
          apply add_nonneg (ih selected (k + 1))
          split
          · exact mul_nonneg (abs_nonneg _) (ih (selected ++ [p]) k)
          · split
            · positivity
            · exact le_rfl

theorem iwaniecThresholdLayer_eq_zero_of_length {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (k : Nat) (hk : tail.length < k) :
    iwaniecThresholdLayer restriction w selected tail k = 0 := by
  induction tail generalizing selected k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => omega
      | succ k =>
          have htail : tail.length < k := by simp only [List.length_cons] at hk; omega
          have hk0 : k ≠ 0 := by omega
          rw [iwaniecThresholdLayer, ih selected (k + 1) (by omega),
            ih (selected ++ [p]) k htail]
          simp [hk0]

/-- First-factor disintegration keeps both the successful child and
the failed last factor. It is an equality of the original finite layer. -/
theorem iwaniecThresholdLayer_eq_sum_firstFactor {α : Type*}
    (restriction : List α → α → Bool) (w : α → Real) (selected tail : List α) (k : Nat) :
    iwaniecThresholdLayer restriction w selected tail (k + 1) =
      ∑ i : Fin tail.length,
        if Even selected.length ∨ restriction selected tail[i] then
          |w tail[i]| * iwaniecThresholdLayer restriction w (selected ++ [tail[i]]) (tail.drop (i.val + 1)) k
        else if k = 0 then |w tail[i]| * |iwaniecListEulerProduct w (tail.drop (i.val + 1))| else 0 := by
  induction tail with
  | nil => simp
  | cons p tail ih =>
      rw [iwaniecThresholdLayer, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero,
        Fin.val_succ, List.getElem_cons_succ]
      exact add_comm _ _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicRealThresholdLayer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The same exact first-failure layer in the paper's real child level.
Every successful selection divides level by that prime; the last failure
retains the complete suffix Euler product. -/
def iwaniecCubicRealThresholdLayer : Nat → Real → List Nat → Nat → Real
  | _, _, [], _ => 0
  | _, _, _ :: _, 0 => 0
  | offset, level, p :: tail, k + 1 =>
      iwaniecCubicRealThresholdLayer offset level tail (k + 1) +
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecCubicRealThresholdLayer (offset + 1) (level / p) tail k
        else if k = 0 then (p : Real)⁻¹ * |iwaniecListEulerProduct iwaniecReciprocalFactorWeight tail| else 0

@[simp] theorem iwaniecCubicRealThresholdLayer_zero (offset : Nat) (level : Real) (tail : List Nat) :
    iwaniecCubicRealThresholdLayer offset level tail 0 = 0 := by cases tail <;> rfl

@[simp] theorem iwaniecCubicRealThresholdLayer_nil (offset : Nat) (level : Real) (k : Nat) :
    iwaniecCubicRealThresholdLayer offset level [] k = 0 := rfl

theorem iwaniecCubicRealThresholdLayer_nonneg (offset : Nat) (level : Real) (tail : List Nat) (k : Nat) :
    0 ≤ iwaniecCubicRealThresholdLayer offset level tail k := by
  induction tail generalizing offset level k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [iwaniecCubicRealThresholdLayer]
          apply add_nonneg (ih offset level (k + 1))
          split
          · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (ih (offset + 1) (level / p) k)
          · split
            · positivity
            · exact le_rfl

theorem iwaniecCubicRealThresholdLayer_eq_zero_of_length
    (offset : Nat) (level : Real) (tail : List Nat) (k : Nat) (hk : tail.length < k) :
    iwaniecCubicRealThresholdLayer offset level tail k = 0 := by
  induction tail generalizing offset level k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => omega
      | succ k =>
          have ht : tail.length < k := by simp only [List.length_cons] at hk; omega
          have hk0 : k ≠ 0 := by omega
          rw [iwaniecCubicRealThresholdLayer, ih offset level (k + 1) (by omega),
            ih (offset + 1) (level / p) k ht]
          simp [hk0]

theorem iwaniecCubicRealThresholdLayer_eq_sum_firstFactor
    (offset : Nat) (level : Real) (tail : List Nat) (k : Nat) :
    iwaniecCubicRealThresholdLayer offset level tail (k + 1) =
      ∑ i : Fin tail.length,
        if Even offset ∨ (tail[i] : Real) ^ 3 < level then
          (tail[i] : Real)⁻¹ * iwaniecCubicRealThresholdLayer (offset + 1) (level / tail[i])
            (tail.drop (i.val + 1)) k
        else if k = 0 then (tail[i] : Real)⁻¹ *
          |iwaniecListEulerProduct iwaniecReciprocalFactorWeight (tail.drop (i.val + 1))| else 0 := by
  induction tail with
  | nil => simp
  | cons p tail ih =>
      rw [iwaniecCubicRealThresholdLayer, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero,
        Fin.val_succ, List.getElem_cons_succ]
      exact add_comm _ _

theorem iwaniecCubicRealThresholdLayer_add_two
    (offset : Nat) (level : Real) (tail : List Nat) (k : Nat) :
    iwaniecCubicRealThresholdLayer (offset + 2) level tail k =
      iwaniecCubicRealThresholdLayer offset level tail k := by
  induction tail generalizing offset level k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => simp
      | succ k =>
          have heven : Even (offset + 2) ↔ Even offset := by
            simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
            omega
          rw [iwaniecCubicRealThresholdLayer, iwaniecCubicRealThresholdLayer]
          simp only [heven]
          rw [ih offset level (k + 1)]
          have hoff : offset + 2 + 1 = (offset + 1) + 2 := by omega
          rw [hoff, ih (offset + 1) (level / p) k]

theorem iwaniecCubicRealThresholdLayer_parity
    (offset : Nat) (level : Real) (tail : List Nat) (k : Nat) (hparity : ¬Even (offset + k)) :
    iwaniecCubicRealThresholdLayer offset level tail k = 0 := by
  induction tail generalizing offset level k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [iwaniecCubicRealThresholdLayer, ih offset level (k + 1) hparity]
          by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
          · have hchild : ¬Even (offset + 1 + k) := by
              simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hparity
            rw [if_pos hc, ih (offset + 1) (level / p) k hchild]
            ring
          · rw [if_neg hc]
            by_cases hk0 : k = 0
            · subst k
              have hodd : Odd offset := Nat.not_even_iff_odd.mp (fun hh => hc (Or.inl hh))
              obtain ⟨m, hm⟩ := hodd
              have heven : Even (offset + 1) := ⟨m + 1, by omega⟩
              exact (hparity heven).elim
            · rw [if_neg hk0]
              ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecThresholdPartialMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecThresholdPartialMass {α : Type*} (restriction : List α → α → Bool) (w : α → Real)
    (selected tail : List α) (depth : Nat) : Real :=
  ∑ k ∈ Finset.range (depth + 1), iwaniecThresholdLayer restriction w selected tail k

@[simp] theorem iwaniecThresholdPartialMass_zero {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) :
    iwaniecThresholdPartialMass restriction w selected tail 0 = 0 := by
  simp [iwaniecThresholdPartialMass]

@[simp] theorem iwaniecThresholdPartialMass_nil {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected : List α) (depth : Nat) :
    iwaniecThresholdPartialMass restriction w selected [] depth = 0 := by
  simp [iwaniecThresholdPartialMass]

theorem iwaniecThresholdPartialMass_nonneg {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (depth : Nat) :
    0 ≤ iwaniecThresholdPartialMass restriction w selected tail depth :=
  Finset.sum_nonneg (fun k _ => iwaniecThresholdLayer_nonneg restriction w selected tail k)

theorem iwaniecThresholdLayer_sum_shift {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (depth : Nat) :
    (∑ k ∈ Finset.range (depth + 1), iwaniecThresholdLayer restriction w selected tail (k + 1)) =
      iwaniecThresholdPartialMass restriction w selected tail (depth + 1) := by
  unfold iwaniecThresholdPartialMass
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [iwaniecThresholdLayer_zero, add_zero]

theorem iwaniecThresholdPartialMass_succ {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (depth : Nat) :
    iwaniecThresholdPartialMass restriction w selected tail (depth + 1) =
      iwaniecThresholdPartialMass restriction w selected tail depth +
        iwaniecThresholdLayer restriction w selected tail (depth + 1) := by
  unfold iwaniecThresholdPartialMass
  rw [Finset.sum_range_succ]

/-- Literal cumulative first-failure recursion with the precise depth
decrement on a successful selection. -/
theorem iwaniecThresholdPartialMass_cons_succ {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected : List α) (p : α) (tail : List α) (depth : Nat) :
    iwaniecThresholdPartialMass restriction w selected (p :: tail) (depth + 1) =
      iwaniecThresholdPartialMass restriction w selected tail (depth + 1) +
        if Even selected.length ∨ restriction selected p then
          |w p| * iwaniecThresholdPartialMass restriction w (selected ++ [p]) tail depth
        else |w p| * |iwaniecListEulerProduct w tail| := by
  rw [← iwaniecThresholdLayer_sum_shift, ← iwaniecThresholdLayer_sum_shift]
  by_cases hc : Even selected.length ∨ restriction selected p
  · simp only [iwaniecThresholdLayer, if_pos hc, Finset.sum_add_distrib,
      iwaniecThresholdPartialMass, Finset.mul_sum]
  · simp only [iwaniecThresholdLayer, if_neg hc, Finset.sum_add_distrib]
    simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecThresholdRealTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Exact layer-by-layer transport from the original natural cubic
predicate to the paper's real quotient. No child level is rounded. -/
theorem iwaniecThresholdLayer_eq_realLevel (y : Nat) (selected factors : List Nat) (k : Nat)
    (hprod : 0 < selected.prod) (hpositive : ∀ p ∈ factors, 0 < p) :
    iwaniecThresholdLayer (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight selected factors k =
      iwaniecCubicRealThresholdLayer selected.length ((y : Real) / selected.prod) factors k := by
  induction factors generalizing selected k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => simp
      | succ k =>
          have hp : 0 < p := hpositive p (by simp)
          have ht : ∀ q ∈ tail, 0 < q := fun q hq => hpositive q (by simp [hq])
          have hchildProd : 0 < (selected ++ [p]).prod := by simpa using Nat.mul_pos hprod hp
          have hchoice : (Even selected.length ∨ iwaniecCubicEvenRestriction y selected p) ↔
              (Even selected.length ∨ (p : Real) ^ 3 < (y : Real) / selected.prod) := by
            rw [iwaniecCubicRestriction_iff_realLevel y p selected hprod]
          have hweight : |iwaniecReciprocalFactorWeight p| = (p : Real)⁻¹ := by
            unfold iwaniecReciprocalFactorWeight
            exact abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))
          rw [iwaniecThresholdLayer, iwaniecCubicRealThresholdLayer,
            ih selected (k + 1) hprod ht, hweight]
          by_cases hc : Even selected.length ∨ (p : Real) ^ 3 < (y : Real) / selected.prod
          · rw [if_pos (hchoice.mpr hc), if_pos hc, ih (selected ++ [p]) k hchildProd ht]
            have hscale := iwaniecCubicRealLevel_append_singleton (y : Real) selected p
            rw [List.length_append, List.length_singleton, ← hscale]
          · rw [if_neg (fun hh => hc (hchoice.mp hh)), if_neg hc]

theorem iwaniecThresholdLayer_root_eq_realLevel (y : Nat) (factors : List Nat) (k : Nat)
    (hpositive : ∀ p ∈ factors, 0 < p) :
    iwaniecThresholdLayer (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight [] factors k =
      iwaniecCubicRealThresholdLayer 0 y factors k := by
  simpa using iwaniecThresholdLayer_eq_realLevel y [] factors k (by simp) hpositive

def iwaniecCubicRealThresholdPartial (offset : Nat) (level : Real) (factors : List Nat) (depth : Nat) : Real :=
  ∑ k ∈ Finset.range (depth + 1), iwaniecCubicRealThresholdLayer offset level factors k

theorem iwaniecThresholdPartialMass_eq_realLevel (y : Nat) (selected factors : List Nat) (depth : Nat)
    (hprod : 0 < selected.prod) (hpositive : ∀ p ∈ factors, 0 < p) :
    iwaniecThresholdPartialMass (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight selected factors depth =
      iwaniecCubicRealThresholdPartial selected.length ((y : Real) / selected.prod) factors depth := by
  unfold iwaniecThresholdPartialMass iwaniecCubicRealThresholdPartial
  apply Finset.sum_congr rfl
  intro k hk
  exact iwaniecThresholdLayer_eq_realLevel y selected factors k hprod hpositive

theorem iwaniecThresholdPartialMass_root_eq_realLevel (y : Nat) (factors : List Nat) (depth : Nat)
    (hpositive : ∀ p ∈ factors, 0 < p) :
    iwaniecThresholdPartialMass (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight [] factors depth =
      iwaniecCubicRealThresholdPartial 0 y factors depth := by
  simpa using iwaniecThresholdPartialMass_eq_realLevel y [] factors depth (by simp) hpositive

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecWeightedDefectExact -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecListEulerProduct_nonneg {α : Type*} (w : α → Real) (tail : List α)
    (hw : ∀ p ∈ tail, w p ≤ 1) : 0 ≤ iwaniecListEulerProduct w tail := by
  induction tail with
  | nil => simp [iwaniecListEulerProduct]
  | cons p tail ih =>
      rw [iwaniecListEulerProduct_cons]
      exact mul_nonneg (sub_nonneg.mpr (hw p (by simp))) (ih (fun q hq => hw q (by simp [hq])))

theorem iwaniecLowerTree_stop_depth_not_even {α : Type*} (r : Nat)
    (restriction : List α → α → Bool) (selected : List α) (p : α)
    (hdepth : selected.length < 2 * r)
    (hstop : ¬(selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p))) :
    ¬Even selected.length := by
  intro heven
  obtain ⟨k, hk⟩ := heven
  apply hstop
  exact ⟨by omega, Or.inl ⟨k, hk⟩⟩

/-- Every stop of this lower tree has even total depth. Thus the Euler
defect has the exact prefix-parity sign, not just an absolute majorant. -/
theorem iwaniecWeightedTreeDefect_eq_signed_stoppedMass {α : Type*}
    (r : Nat) (restriction : List α → α → Bool) (w : α → Real)
    (selected tail : List α) (hdepth : selected.length < 2 * r)
    (hw : ∀ p ∈ tail, 0 ≤ w p ∧ w p ≤ 1) :
    iwaniecWeightedTreeDefect r restriction w selected tail =
      (-1 : Real) ^ selected.length * iwaniecWeightedStoppedMass r restriction w selected tail := by
  induction tail generalizing selected with
  | nil => simp [iwaniecWeightedTreeDefect, iwaniecWeightedLowerTreeSum, iwaniecListEulerProduct, iwaniecWeightedStoppedMass]
  | cons p tail ih =>
      have hwp := (hw p (by simp)).1
      have htail : ∀ q ∈ tail, 0 ≤ w q ∧ w q ≤ 1 := fun q hq => hw q (by simp [hq])
      have hskip := ih selected hdepth htail
      by_cases hselect : selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p)
      · have hchild := ih (selected ++ [p]) (by simpa using hselect.1) htail
        have hsign : (-1 : Real) ^ (selected ++ [p]).length = -((-1 : Real) ^ selected.length) := by
          rw [List.length_append, List.length_singleton, pow_succ]
          ring
        rw [iwaniecWeightedTreeDefect_cons_of_select r restriction w selected p tail hselect,
          iwaniecWeightedStoppedMass, if_pos hselect, abs_of_nonneg hwp, hskip, hchild, hsign]
        ring
      · have hnotEven := iwaniecLowerTree_stop_depth_not_even r restriction selected p hdepth hselect
        have hsign : (-1 : Real) ^ selected.length = -1 := by simp [neg_one_pow_eq_ite, hnotEven]
        have hEuler := iwaniecListEulerProduct_nonneg w tail (fun q hq => (htail q hq).2)
        rw [iwaniecWeightedTreeDefect_cons_of_not_select r restriction w selected p tail hselect,
          iwaniecWeightedStoppedMass, if_neg hselect, abs_of_nonneg hwp, abs_of_nonneg hEuler, hskip, hsign]
        ring

theorem iwaniecLowerTree_eq_euler_sub_stoppedMass {α : Type*}
    {r : Nat} (hr : 0 < r) (restriction : List α → α → Bool) (w : α → Real) (tail : List α)
    (hw : ∀ p ∈ tail, 0 ≤ w p ∧ w p ≤ 1) :
    iwaniecWeightedLowerTreeSum r restriction w [] tail =
      iwaniecListEulerProduct w tail - iwaniecWeightedStoppedMass r restriction w [] tail := by
  have hh := iwaniecWeightedTreeDefect_eq_signed_stoppedMass r restriction w [] tail
    (by simp only [List.length_nil]; omega) hw
  simp only [List.length_nil, pow_zero, one_mul, iwaniecWeightedTreeDefect] at hh
  linarith only [hh]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodScaledRadius -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- Keep the full Littlewood width: any fixed multiple of the earlier
conservative radius fits once `log log T` exceeds that multiple. -/
theorem tao_scaled_baseRadius_le_littlewoodWidth {D T : Real}
    (hT : 1 < T) (hL : 1 < Real.log T)
    (hll : 1 ≤ Real.log (Real.log T)) (hD : D ≤ Real.log (Real.log T)) :
    D * taoZeroFreeBaseRadius T ≤ taoLittlewoodWidth T (taoLittlewoodR T) := by
  let L := Real.log T
  let l := Real.log L
  have hLp : 0 < L := by dsimp [L]; linarith
  have hlp : 0 < l := by dsimp [l, L]; linarith
  have hlL : l ≤ L := by
    have ht := Real.log_le_sub_one_of_pos hLp
    dsimp [l]
    linarith
  have hR : (taoLittlewoodR T : Real) < 8 * L / l + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hRl : (taoLittlewoodR T : Real) * l ≤ 9 * L := by
    have ht := (mul_lt_mul_of_pos_right hR hlp).le
    have heq : (8 * L / l + 1) * l = 8 * L + l := by field_simp
    rw [heq] at ht
    linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    linarith
  have hRpos : 0 < (taoLittlewoodR T : Real) := by
    exact_mod_cast taoLittlewoodR_one hT hL
  have hdenp : 0 < (taoLittlewoodR T : Real) * Real.log 2 := mul_pos hRpos hlog2p
  have hdenl : l * ((taoLittlewoodR T : Real) * Real.log 2) ≤ 9 * L := by
    have ht := mul_le_mul_of_nonneg_left hlog2le (mul_nonneg hRpos.le hlp.le)
    nlinarith
  have hdenD : D * ((taoLittlewoodR T : Real) * Real.log 2) ≤ 100 * L := by
    have ht := mul_le_mul_of_nonneg_right hD hdenp.le
    change D * ((taoLittlewoodR T : Real) * Real.log 2) ≤
      l * ((taoLittlewoodR T : Real) * Real.log 2) at ht
    linarith
  unfold taoZeroFreeBaseRadius taoLittlewoodWidth
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (show 0 < 100 * Real.log T by positivity) hdenp).mpr
  have ht := mul_le_mul_of_nonneg_left hdenD hlp.le
  dsimp [l, L] at ht
  nlinarith only [ht]

theorem eventually_taoScaledNearbyFrequencyConditions (D : Real) (hD : 0 ≤ D) :
    ∀ᶠ T : Real in atTop, ∀ U ∈ Set.Icc (T - 1) (T + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧ 4 ≤ U ∧ 1 ≤ Real.log U ∧
      D * taoZeroFreeBaseRadius T / 4 ≤ taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log T := by
  have hshift : Tendsto (fun T : Real => T - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  have hs := ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hshift).eventually_ge_atTop
    (max 1 D)
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2)
  have hll := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (2 * Real.log 2)
  filter_upwards [eventually_taoNearbyFrequencyConditions, hs, hL, hll,
    eventually_ge_atTop 5] with T hnear hs hL hll hT
  intro U hU
  obtain ⟨hfinal, hU4, hUL, _hold, hcompare⟩ := hnear U hU
  have hLshift : 0 < Real.log (T - 1) := Real.log_pos (by linarith)
  have hlogmono := Real.log_le_log (by linarith : 0 < T - 1) hU.1
  have hllmono := Real.log_le_log hLshift hlogmono
  have hllU : 1 ≤ Real.log (Real.log U) := (le_max_left _ _).trans (hs.trans hllmono)
  have hDU : D ≤ Real.log (Real.log U) := (le_max_right _ _).trans (hs.trans hllmono)
  have hULstrict : 1 < Real.log U := by
    have ht := Real.exp_le_exp.mpr hllU
    rw [Real.exp_log (by linarith : 0 < Real.log U)] at ht
    exact (Real.one_lt_exp_iff.mpr one_pos).trans_le ht
  have hbase := taoZeroFreeBaseRadius_quarter_le_of_near
    (by linarith) hU.1 hU.2 hL hll hllU
  have hwidth := tao_scaled_baseRadius_le_littlewoodWidth (by linarith : 1 < U)
    hULstrict hllU hDU
  refine ⟨hfinal, hU4, hUL, ?_, hcompare⟩
  calc
    _ = D * (taoZeroFreeBaseRadius T / 4) := by ring
    _ ≤ D * taoZeroFreeBaseRadius U := mul_le_mul_of_nonneg_left hbase hD
    _ ≤ _ := hwidth

theorem tendsto_taoZeroFreeBaseRadius :
    Tendsto taoZeroFreeBaseRadius atTop (nhds 0) := by
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop).div_const 100
  unfold taoZeroFreeBaseRadius
  simpa [Function.comp_def, div_div, mul_comm] using ht

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaScaledResidual -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem exists_taoAdjustedResidual_of_radius_and_nearby_conditions
    (y η q : Real) (hη : 0 < η) (hq : 0 < q)
    (hL : 1 < Real.log (taoLogFrequency y))
    (hqhalf : q / 4 ≤ 1 / 2) (hηhalf : η ≤ 1 / 2) (hqimag : q / 4 < |y|)
    (hnear : ∀ U ∈ Set.Icc (taoLogFrequency y - 1) (taoLogFrequency y + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧ 4 ≤ U ∧ 1 ≤ Real.log U ∧
      q / 4 ≤ taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log (taoLogFrequency y)) :
    ∃ R : Real, ∃ G : Complex → Complex,
      R ∈ Set.Ioo (q / 8) (q / 4) ∧
      (∀ z ∈ closedBall (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) R, G z ≠ 0) ∧
      taoZetaLogDerivative (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) R =
        -logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) ∧
      ‖logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I)‖ ≤
        4 * (1 + Real.log ((2 : Real) ^ 48 * (Real.log (taoLogFrequency y)) ^ 2) +
          4 * Real.log (1 + 1 / η)) / R := by
  let T := taoLogFrequency y
  let σ := 1 + η
  let c : Complex := (σ : Complex) + (y : Complex) * Complex.I
  let C : Real := (2 : Real) ^ 48 * (Real.log T) ^ 2
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hy : y ≠ 0 := by intro hy; subst y; simp at hqimag; linarith
  have hT : 0 < T := taoLogFrequency_pos hy
  obtain ⟨R, hR, hSphere⟩ := exists_zetaZeroFreeSphereRadius c (show q / 8 < q / 4 by linarith)
  have hRpos : 0 < R := by linarith [hR.1]
  have hRhalf : R ≤ 1 / 2 := hR.2.le.trans hqhalf
  have hAvoid : ∀ z ∈ closedBall c R, z ≠ 1 :=
    closedBall_avoids_one_of_radius_lt_abs_imaginary (hR.2.trans hqimag)
  have hnearAt (z : Complex) (hz : z ∈ sphere c R) :
      TaoLittlewoodFinalFrequencyConditions (taoLogFrequency z.im) ∧
      4 ≤ taoLogFrequency z.im ∧ 1 ≤ Real.log (taoLogFrequency z.im) ∧
      q / 4 ≤ taoLittlewoodWidth (taoLogFrequency z.im) (taoLittlewoodR (taoLogFrequency z.im)) ∧
      Real.log (taoLogFrequency z.im) ≤ 2 * Real.log T := by
    have hf := abs_taoLogFrequency_sub_le_dist_imaginary_centers z σ y
    rw [mem_sphere.mp hz] at hf
    have habs : |taoLogFrequency z.im - T| ≤ 1 := hf.trans (by linarith)
    apply hnear
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
  have hBoundary : ∀ z ∈ sphere c R, ‖riemannZeta z‖ ≤ C := by
    apply riemannZeta_norm_le_on_littlewood_disk_sphere hT
      (show 0 ≤ Real.log T by dsimp [T]; linarith) hσ.le
      (show σ ≤ 3 / 2 by dsimp [σ]; linarith) hRpos hRhalf
    · intro z hz; exact (hnearAt z hz).1
    · intro z hz; exact (hnearAt z hz).2.1
    · intro z hz; exact (hnearAt z hz).2.2.1
    · intro z hz; exact hR.2.le.trans (hnearAt z hz).2.2.2.1
    · intro z hz; exact (hnearAt z hz).2.2.2.2
  obtain ⟨G, _hG, hGnz, _hGupper, _hcenter, hexact, hbound⟩ :=
    exists_taoZetaAdjustedResidual_logDeriv_bound σ y R C hσ hRpos hAvoid hSphere hBoundary
  refine ⟨R, G, hR, hGnz, hexact, ?_⟩
  simpa only [σ, C, T, add_sub_cancel_left] using hbound

theorem taoCanonicalResidual_raw_le_scaled_linear
    {a η D T R : Real} (ha : 0 < a) (hD : 0 < D)
    (hL : 1 < Real.log T) (hll : 1 ≤ Real.log (Real.log T))
    (hR : D * taoZeroFreeBaseRadius T / 8 < R)
    (hη : a / Real.log T ≤ η) :
    4 * (1 + Real.log ((2 : Real) ^ 48 * (Real.log T) ^ 2) +
      4 * Real.log (1 + 1 / η)) / R ≤
        (taoCanonicalResidualConstant a / D) * Real.log T := by
  have hscaled : taoZeroFreeBaseRadius T / 8 < R / D := by
    apply (lt_div_iff₀ hD).mpr
    nlinarith only [hR]
  have ht := div_le_div_of_nonneg_right
    (taoCanonicalResidual_raw_le_linear ha hL hll hscaled hη) hD.le
  convert ht using 1 <;> field_simp <;> ring

theorem exists_taoScaledAdjustedResidual_common_shift
    (D y η a : Real) (hD : 0 < D) (ha : 0 < a)
    (hL : 1 < Real.log (taoLogFrequency y))
    (hll : 1 ≤ Real.log (Real.log (taoLogFrequency y)))
    (hqhalf : D * taoZeroFreeBaseRadius (taoLogFrequency y) / 4 ≤ 1 / 2)
    (hηhalf : η ≤ 1 / 2)
    (hqimag : D * taoZeroFreeBaseRadius (taoLogFrequency y) / 4 < |y|)
    (hηlower : a / Real.log (taoLogFrequency y) ≤ η)
    (hnear : ∀ U ∈ Set.Icc (taoLogFrequency y - 1) (taoLogFrequency y + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧ 4 ≤ U ∧ 1 ≤ Real.log U ∧
      D * taoZeroFreeBaseRadius (taoLogFrequency y) / 4 ≤ taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log (taoLogFrequency y)) :
    ∃ R : Real, ∃ G : Complex → Complex,
      R ∈ Set.Ioo (D * taoZeroFreeBaseRadius (taoLogFrequency y) / 8)
        (D * taoZeroFreeBaseRadius (taoLogFrequency y) / 4) ∧
      (∀ z ∈ closedBall (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) R, G z ≠ 0) ∧
      taoZetaLogDerivative (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) R =
        -logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) ∧
      ‖logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I)‖ ≤
        (taoCanonicalResidualConstant a / D) * Real.log (taoLogFrequency y) := by
  have hη : 0 < η := (div_pos ha (by linarith)).trans_le hηlower
  have hq : 0 < D * taoZeroFreeBaseRadius (taoLogFrequency y) :=
    mul_pos hD (taoZeroFreeBaseRadius_pos hL)
  obtain ⟨R, G, hR, hG, heq, hraw⟩ := exists_taoAdjustedResidual_of_radius_and_nearby_conditions
    y η (D * taoZeroFreeBaseRadius (taoLogFrequency y)) hη hq hL hqhalf hηhalf hqimag hnear
  exact ⟨R, G, hR, hG, heq, hraw.trans
    (taoCanonicalResidual_raw_le_scaled_linear ha hD hL hll hR.1 hηlower)⟩

end

end Erdos1212Kernel
end
