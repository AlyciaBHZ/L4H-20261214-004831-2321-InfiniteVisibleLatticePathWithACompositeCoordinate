import Erdos1212Kernel.Part016
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Erdos1212Kernel.TaoZetaCanonicalResidual -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


/-- One high-frequency adjusted residual, with the radius selected from
the canonical conservative Littlewood scale and every boundary point
handled by the two-sided log-squared zeta bound. -/
theorem exists_taoCanonicalAdjustedResidual_of_nearby_conditions
    (a t : Real) (ha : 0 < a)
    (hL : 1 < Real.log (taoLogFrequency t))
    (hqhalf : taoZeroFreeBaseRadius (taoLogFrequency t) / 4 ≤ 1 / 2)
    (hahalf : a / Real.log (taoLogFrequency t) ≤ 1 / 2)
    (hqimag : taoZeroFreeBaseRadius (taoLogFrequency t) / 4 < |t|)
    (hnear : ∀ U ∈ Set.Icc (taoLogFrequency t - 1)
        (taoLogFrequency t + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius (taoLogFrequency t) / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log (taoLogFrequency t)) :
    ∃ R : Real, ∃ G : Complex → Complex,
      R ∈ Set.Ioo (taoZeroFreeBaseRadius (taoLogFrequency t) / 8)
        (taoZeroFreeBaseRadius (taoLogFrequency t) / 4) ∧
      (∀ ρ : Complex, riemannZeta ρ = 0 →
        dist ρ
          (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
            (t : Complex) * Complex.I) ≠ R) ∧
      AnalyticOnNhd Complex G
        (closedBall
          (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
            (t : Complex) * Complex.I) R) ∧
      (∀ z ∈ closedBall
        (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
          (t : Complex) * Complex.I) R, G z ≠ 0) ∧
      taoZetaLogDerivative
          (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
            (t : Complex) * Complex.I) +
          taoZetaAdjustedReciprocalSum
            (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
              (t : Complex) * Complex.I) R =
        -logDeriv G
          (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
            (t : Complex) * Complex.I) ∧
      ‖logDeriv G
          (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
            (t : Complex) * Complex.I)‖ ≤
        4 * (1 + Real.log
            ((2 : Real) ^ 48 * (Real.log (taoLogFrequency t)) ^ 2) +
          4 * Real.log
            (1 + 1 / ((1 + a / Real.log (taoLogFrequency t)) - 1))) / R := by
  let T : Real := taoLogFrequency t
  let L : Real := Real.log T
  let σ : Real := 1 + a / L
  let C : Real := (2 : Real) ^ 48 * L ^ 2
  let c : Complex := (σ : Complex) + (t : Complex) * Complex.I
  have hqpos := taoZeroFreeBaseRadius_pos hL
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hqimag
    linarith
  have hTpos : 0 < T := by simpa only [T] using taoLogFrequency_pos ht
  have hLpos : 0 < L := by unfold L; linarith
  have hσ1 : 1 < σ := by unfold σ; have := div_pos ha hLpos; linarith
  have hσupper : σ ≤ 3 / 2 := by unfold σ; linarith
  obtain ⟨R, hRmem, hSphere⟩ := exists_taoZeroFreeRadius c hL
  have hRpos : 0 < R := by linarith [hRmem.1]
  have hRhalf : R ≤ 1 / 2 := hRmem.2.le.trans hqhalf
  have hAvoid : ∀ z ∈ closedBall c R, z ≠ 1 := by
    exact closedBall_avoids_one_of_radius_lt_abs_imaginary
      (hRmem.2.trans hqimag)
  have hnearAt (z : Complex) (hz : z ∈ sphere c R) :
      TaoLittlewoodFinalFrequencyConditions (taoLogFrequency z.im) ∧
      4 ≤ taoLogFrequency z.im ∧
      1 ≤ Real.log (taoLogFrequency z.im) ∧
      taoZeroFreeBaseRadius T / 4 ≤
        taoLittlewoodWidth (taoLogFrequency z.im)
          (taoLittlewoodR (taoLogFrequency z.im)) ∧
      Real.log (taoLogFrequency z.im) ≤ 2 * Real.log T := by
    have hfreq := abs_taoLogFrequency_sub_le_dist_imaginary_centers z σ t
    rw [mem_sphere.mp hz] at hfreq
    have hnearOne : |taoLogFrequency z.im - T| ≤ 1 := by
      exact hfreq.trans (hRmem.2.le.trans (hqhalf.trans (by norm_num)))
    have hUmem : taoLogFrequency z.im ∈ Set.Icc (T - 1) (T + 1) := by
      rw [Set.mem_Icc]
      rcases abs_le.mp hnearOne with ⟨hl, hu⟩
      constructor <;> linarith
    simpa only [T] using hnear (taoLogFrequency z.im) (by simpa only [T] using hUmem)
  have hBoundary : ∀ z ∈ sphere c R, ‖riemannZeta z‖ ≤ C := by
    apply riemannZeta_norm_le_on_littlewood_disk_sphere hTpos hLpos.le
      hσ1.le hσupper hRpos hRhalf
    · intro z hz
      exact (hnearAt z hz).1
    · intro z hz
      exact (hnearAt z hz).2.1
    · intro z hz
      exact (hnearAt z hz).2.2.1
    · intro z hz
      exact hRmem.2.le.trans (hnearAt z hz).2.2.2.1
    · intro z hz
      exact (hnearAt z hz).2.2.2.2
  obtain ⟨G, hG, hGnz, _hGupper, _hcenter, hexact, hbound⟩ :=
    exists_taoZetaAdjustedResidual_logDeriv_bound σ t R C hσ1 hRpos
      hAvoid hSphere hBoundary
  refine ⟨R, G, ?_, hSphere, ?_, ?_, ?_, ?_⟩
  · simpa only [T] using hRmem
  · simpa only [c, σ, L, T] using hG
  · simpa only [c, σ, L, T] using hGnz
  · simpa only [c, σ, L, T] using hexact
  · simpa only [c, σ, C, L, T] using hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaCanonicalResidualThreshold -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Topology


def taoCanonicalResidualConstant (a : Real) : Real :=
  3200 * (7 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a))

theorem taoCanonicalResidual_raw_le_linear
    {a η T R : Real} (ha : 0 < a)
    (hL : 1 < Real.log T) (hll : 1 ≤ Real.log (Real.log T))
    (hR : taoZeroFreeBaseRadius T / 8 < R)
    (hη : a / Real.log T ≤ η) :
    4 * (1 + Real.log ((2 : Real) ^ 48 * (Real.log T) ^ 2) +
      4 * Real.log (1 + 1 / η)) / R ≤
        taoCanonicalResidualConstant a * Real.log T := by
  let L : Real := Real.log T
  let l : Real := Real.log L
  let K : Real := 7 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a)
  have hLpos : 0 < L := by unfold L; linarith
  have hlpos : 0 < l := by unfold l; linarith
  have hapos : 0 < a := ha
  have hηpos : 0 < η := (div_pos ha hLpos).trans_le hη
  have hInv : 1 / η ≤ L / a := by
    calc
      1 / η ≤ 1 / (a / L) := one_div_le_one_div_of_le (div_pos ha hLpos) hη
      _ = L / a := by field_simp [ha.ne', hLpos.ne']
  have hCLog : Real.log ((2 : Real) ^ 48 * L ^ 2) =
      48 * Real.log 2 + 2 * l := by
    rw [Real.log_mul (pow_ne_zero 48 (by norm_num : (2 : Real) ≠ 0))
      (pow_ne_zero 2 hLpos.ne'), Real.log_pow, Real.log_pow]
    norm_num
    rfl
  have hlogArg : Real.log (1 + 1 / η) ≤ Real.log (1 + 1 / a) + l := by
    have hL1 : 1 ≤ L := by linarith
    have harg : 1 + 1 / η ≤ (1 + 1 / a) * L := by
      have haInv : 0 ≤ 1 / a := by positivity
      have hfirst : 1 + 1 / η ≤ 1 + L / a := add_le_add_right hInv 1
      apply hfirst.trans
      field_simp [ha.ne']
      nlinarith
    have hfacpos : 0 < 1 + 1 / a := by positivity
    calc
      Real.log (1 + 1 / η) ≤ Real.log ((1 + 1 / a) * L) :=
        Real.log_le_log (by positivity) harg
      _ = Real.log (1 + 1 / a) + l := by
        rw [Real.log_mul hfacpos.ne' hLpos.ne']
  have hKpos : 0 < K := by
    unfold K
    have hlog2 := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
    have haInv : 0 ≤ 1 / a := by positivity
    have hloga := Real.log_nonneg (by linarith : (1 : Real) ≤ 1 + 1 / a)
    linarith
  have hM :
      1 + Real.log ((2 : Real) ^ 48 * L ^ 2) +
          4 * Real.log (1 + 1 / η) ≤ K * l := by
    rw [hCLog]
    have hconst0 : 0 ≤ 1 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a) := by
      have hlog2 := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
      have haInv : 0 ≤ 1 / a := by positivity
      have hloga := Real.log_nonneg (by linarith : (1 : Real) ≤ 1 + 1 / a)
      linarith
    have hconst := mul_le_mul_of_nonneg_left hll hconst0
    change 1 + (48 * Real.log 2 + 2 * l) + 4 * Real.log (1 + 1 / η) ≤
      (7 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a)) * l
    nlinarith
  have hRlower : l / (800 * L) < R := by
    unfold taoZeroFreeBaseRadius at hR
    convert hR using 1 <;> ring
  have hfracpos : 0 < l / (800 * L) := by positivity
  have hRpos : 0 < R := hfracpos.trans hRlower
  apply (div_le_iff₀ hRpos).2
  have hcross' := (div_lt_iff₀ (by positivity : 0 < 800 * L)).mp hRlower
  have hcross : 800 * L * R > l := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : Real) ≤ 4)
  unfold taoCanonicalResidualConstant
  change 4 * (1 + Real.log ((2 : Real) ^ 48 * L ^ 2) +
      4 * Real.log (1 + 1 / η)) ≤ 3200 * K * L * R
  nlinarith [mul_pos hKpos (sub_pos.mpr hcross)]

theorem exists_taoCanonicalAdjustedResidual_common_shift
    (y η amin : Real) (hamin : 0 < amin)
    (hL : 1 < Real.log (taoLogFrequency y))
    (hll : 1 ≤ Real.log (Real.log (taoLogFrequency y)))
    (hqhalf : taoZeroFreeBaseRadius (taoLogFrequency y) / 4 ≤ 1 / 2)
    (hηhalf : η ≤ 1 / 2)
    (hqimag : taoZeroFreeBaseRadius (taoLogFrequency y) / 4 < |y|)
    (hηlower : amin / Real.log (taoLogFrequency y) ≤ η)
    (hnear : ∀ U ∈ Set.Icc (taoLogFrequency y - 1)
        (taoLogFrequency y + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius (taoLogFrequency y) / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log (taoLogFrequency y)) :
    ∃ R : Real, ∃ G : Complex → Complex,
      R ∈ Set.Ioo (taoZeroFreeBaseRadius (taoLogFrequency y) / 8)
        (taoZeroFreeBaseRadius (taoLogFrequency y) / 4) ∧
      (∀ ρ : Complex, riemannZeta ρ = 0 →
        dist ρ (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) ≠ R) ∧
      (∀ z ∈ closedBall
        (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) R, G z ≠ 0) ∧
      taoZetaLogDerivative
          (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) +
          taoZetaAdjustedReciprocalSum
            (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) R =
        -logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I) ∧
      ‖logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I)‖ ≤
        taoCanonicalResidualConstant amin * Real.log (taoLogFrequency y) := by
  let L : Real := Real.log (taoLogFrequency y)
  let b : Real := η * L
  have hLpos : 0 < L := by unfold L; linarith
  have hηpos : 0 < η := (div_pos hamin hLpos).trans_le hηlower
  have hb : 0 < b := mul_pos hηpos hLpos
  have hbdiv : b / L = η := by unfold b; field_simp [hLpos.ne']
  have hshift : b / Real.log (taoLogFrequency y) = η := by
    simpa only [L] using hbdiv
  obtain ⟨R, G, hRmem, hSphere, _hG, hGnz, hexact, hraw⟩ :=
    exists_taoCanonicalAdjustedResidual_of_nearby_conditions b y hb hL hqhalf
      (by rw [hbdiv]; exact hηhalf) hqimag hnear
  have hscalar := taoCanonicalResidual_raw_le_linear hamin hL hll hRmem.1 hηlower
  refine ⟨R, G, hRmem, ?_, ?_, ?_, ?_⟩
  · simpa only [hshift] using hSphere
  · simpa only [hshift] using hGnz
  · simpa only [hshift] using hexact
  · have hraw' :
        ‖logDeriv G (((1 + η : Real) : Complex) + (y : Complex) * Complex.I)‖ ≤
          4 * (1 + Real.log
              ((2 : Real) ^ 48 * (Real.log (taoLogFrequency y)) ^ 2) +
            4 * Real.log (1 + 1 / η)) / R := by
      simpa only [hshift, add_sub_cancel_left] using hraw
    exact hraw'.trans hscalar

theorem exists_eventual_taoCanonicalAdjustedResidual_linear
    (a : Real) (ha : 0 < a) :
    ∃ Q T₀ : Real, Q = taoCanonicalResidualConstant a ∧ 0 < Q ∧ ∀ t : Real,
      T₀ ≤ taoLogFrequency t →
      ∃ R : Real, ∃ G : Complex → Complex,
        R ∈ Set.Ioo (taoZeroFreeBaseRadius (taoLogFrequency t) / 8)
          (taoZeroFreeBaseRadius (taoLogFrequency t) / 4) ∧
        (∀ ρ : Complex, riemannZeta ρ = 0 →
          dist ρ
            (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
              (t : Complex) * Complex.I) ≠ R) ∧
        (∀ z ∈ closedBall
          (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
            (t : Complex) * Complex.I) R, G z ≠ 0) ∧
        taoZetaLogDerivative
            (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
              (t : Complex) * Complex.I) +
            taoZetaAdjustedReciprocalSum
              (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
                (t : Complex) * Complex.I) R =
          -logDeriv G
            (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
              (t : Complex) * Complex.I) ∧
        ‖logDeriv G
            (((1 + a / Real.log (taoLogFrequency t) : Real) : Complex) +
              (t : Complex) * Complex.I)‖ ≤
          Q * Real.log (taoLogFrequency t) := by
  obtain ⟨Tnear, hnear⟩ := exists_taoNearbyFrequencyThreshold
  let K : Real := 7 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a)
  let Q : Real := taoCanonicalResidualConstant a
  have hKpos : 0 < K := by
    unfold K
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have haInv : 0 ≤ 1 / a := by positivity
    have hloga : 0 ≤ Real.log (1 + 1 / a) :=
      Real.log_nonneg (by linarith)
    linarith
  have hQpos : 0 < Q := by unfold Q taoCanonicalResidualConstant; positivity
  have hevent : ∀ᶠ T : Real in atTop,
      Tnear ≤ T ∧ 1 < Real.log T ∧
      1 ≤ Real.log (Real.log T) ∧
      2 * a ≤ Real.log T ∧ 1 ≤ T := by
    filter_upwards [eventually_ge_atTop Tnear,
      Real.tendsto_log_atTop.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * a),
      eventually_ge_atTop 1] with T hTnear hL hll haL hT1
    exact ⟨hTnear, hL, hll, haL, hT1⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨Q, T₀, rfl, hQpos, fun t ht => ?_⟩
  let T : Real := taoLogFrequency t
  let L : Real := Real.log T
  let l : Real := Real.log L
  obtain ⟨hTnear, hL, hll, haL, hT1⟩ := hT₀ T (by simpa only [T] using ht)
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < L := by unfold L; linarith
  have hlpos : 0 < l := by unfold l; linarith
  have hlogLle : l ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLpos
    dsimp only [l]
    linarith
  have hqsmall : taoZeroFreeBaseRadius T / 4 ≤ 1 / 400 := by
    unfold taoZeroFreeBaseRadius
    change l / (100 * L) / 4 ≤ 1 / 400
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (100 * L) * 4)
      (by norm_num : (0 : Real) < 400)).2
    nlinarith
  have hqhalf : taoZeroFreeBaseRadius T / 4 ≤ 1 / 2 :=
    hqsmall.trans (by norm_num)
  have hahalf : a / L ≤ 1 / 2 := by
    apply (div_le_iff₀ hLpos).2
    nlinarith
  have habs : |t| = (2 * Real.pi) * T := by
    unfold T taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hqimag : taoZeroFreeBaseRadius T / 4 < |t| := by
    rw [habs]
    have hpi := Real.pi_gt_three
    nlinarith
  have hnearT : ∀ U ∈ Set.Icc (T - 1) (T + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius T / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log T :=
    fun U hU => hnear T U hTnear hU
  obtain ⟨R, G, hRmem, hSphere, _hG, hGnz, hexact, hraw⟩ :=
    exists_taoCanonicalAdjustedResidual_of_nearby_conditions a t ha
      (by simpa only [T] using hL) (by simpa only [T] using hqhalf)
      (by simpa only [T, L] using hahalf) (by simpa only [T] using hqimag)
      (by simpa only [T] using hnearT)
  have hCLog : Real.log ((2 : Real) ^ 48 * L ^ 2) =
      48 * Real.log 2 + 2 * l := by
    rw [Real.log_mul (pow_ne_zero 48 (by norm_num : (2 : Real) ≠ 0))
      (pow_ne_zero 2 hLpos.ne'), Real.log_pow, Real.log_pow]
    norm_num
    rfl
  have hrecip : 1 / ((1 + a / L) - 1) = L / a := by
    field_simp [ha.ne', hLpos.ne']
    ring
  have hlogArg : Real.log (1 + L / a) ≤ Real.log (1 + 1 / a) + l := by
    have haInv : 0 ≤ 1 / a := by positivity
    have harg : 1 + L / a ≤ (1 + 1 / a) * L := by
      have hL1 : 1 ≤ L := by linarith
      field_simp [ha.ne']
      nlinarith
    have hfacpos : 0 < 1 + 1 / a := by positivity
    calc
      Real.log (1 + L / a) ≤ Real.log ((1 + 1 / a) * L) :=
        Real.log_le_log (by positivity) harg
      _ = Real.log (1 + 1 / a) + l := by
        rw [Real.log_mul hfacpos.ne' hLpos.ne']
  have hM :
      1 + Real.log ((2 : Real) ^ 48 * L ^ 2) +
          4 * Real.log (1 + 1 / ((1 + a / L) - 1)) ≤ K * l := by
    rw [hCLog, hrecip]
    have hconst : 1 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a) ≤
        (1 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a)) * l := by
      have hconst0 : 0 ≤ 1 + 48 * Real.log 2 + 4 * Real.log (1 + 1 / a) := by
        have hlog2 := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
        have haInv : 0 ≤ 1 / a := by positivity
        have hloga := Real.log_nonneg (by linarith : (1 : Real) ≤ 1 + 1 / a)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hll hconst0
      simpa only [mul_one] using hmul
    dsimp only [K]
    nlinarith
  have hRlower : l / (800 * L) < R := by
    have := hRmem.1
    unfold taoZeroFreeBaseRadius at this
    convert this using 1 <;> ring
  have hlinear :
      4 * (1 + Real.log ((2 : Real) ^ 48 * L ^ 2) +
        4 * Real.log (1 + 1 / ((1 + a / L) - 1))) / R ≤ Q * L := by
    have hfracpos : 0 < l / (800 * L) := by positivity
    have hRpos : 0 < R := hfracpos.trans hRlower
    apply (div_le_iff₀ hRpos).2
    have hcross' := (div_lt_iff₀ (by positivity : 0 < 800 * L)).mp hRlower
    have hcross : 800 * L * R > l := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : Real) ≤ 4)
    dsimp only [Q, taoCanonicalResidualConstant]
    have hKl : 0 < K * l := mul_pos hKpos hlpos
    nlinarith [mul_pos hKpos (sub_pos.mpr hcross)]
  refine ⟨R, G, ?_, hSphere, ?_, ?_, ?_⟩
  · simpa only [T] using hRmem
  · simpa only [T, L] using hGnz
  · simpa only [T, L] using hexact
  · have hlinear' :
        4 * (1 + Real.log
            ((2 : Real) ^ 48 * (Real.log (taoLogFrequency t)) ^ 2) +
          4 * Real.log
            (1 + 1 / ((1 + a / Real.log (taoLogFrequency t)) - 1))) / R ≤
          Q * Real.log (taoLogFrequency t) := by
      simpa only [T, L] using hlinear
    exact hraw.trans hlinear'

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaZeroFreeParameter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem tendsto_mul_taoCanonicalResidualConstant_scaled_nhdsGT_zero :
    Tendsto (fun a : Real =>
      a * taoCanonicalResidualConstant (20 * a / 21))
      (𝓝[>] 0) (nhds 0) := by
  let c : Real := 21 / 20
  have hcpos : 0 < c := by unfold c; norm_num
  have hid : Tendsto (fun a : Real => a) (𝓝[>] 0) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hshift : Tendsto (fun a : Real => a + c) (𝓝[>] 0) (nhds c) := by
    simpa using hid.add_const c
  have hlogShift : Tendsto (fun a : Real => Real.log (a + c))
      (𝓝[>] 0) (nhds (Real.log c)) :=
    (Real.continuousAt_log hcpos.ne').tendsto.comp hshift
  have hfirst : Tendsto (fun a : Real => a * Real.log (a + c))
      (𝓝[>] 0) (nhds 0) := by
    simpa using hid.mul hlogShift
  have hself : Tendsto (fun a : Real => a * Real.log a)
      (𝓝[>] 0) (nhds 0) := by
    simpa only [Real.rpow_one, mul_comm] using
      tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hlogRatio : Tendsto (fun a : Real =>
      a * Real.log (1 + 1 / (20 * a / 21)))
      (𝓝[>] 0) (nhds 0) := by
    have hdiff : Tendsto (fun a : Real =>
        a * Real.log (a + c) - a * Real.log a)
        (𝓝[>] 0) (nhds 0) := by
      simpa using hfirst.sub hself
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hapos : 0 < a := ha
    have harg : 1 + 1 / (20 * a / 21) = (a + c) / a := by
      unfold c
      field_simp [hapos.ne']
    rw [harg, Real.log_div (by positivity : a + c ≠ 0) hapos.ne']
    ring
  unfold taoCanonicalResidualConstant
  have hconst : Tendsto (fun a : Real =>
      a * (3200 * (7 + 48 * Real.log 2))) (𝓝[>] 0) (nhds 0) := by
    convert hid.const_mul (3200 * (7 + 48 * Real.log 2)) using 1
    · funext a
      ring
    · ring
  have hlogScaled : Tendsto (fun a : Real =>
      a * (3200 * 4 * Real.log (1 + 1 / (20 * a / 21))))
      (𝓝[>] 0) (nhds 0) := by
    convert hlogRatio.const_mul (3200 * 4) using 1
    · funext a
      ring
    · ring
  convert hconst.add hlogScaled using 1
  · funext a
    ring
  · ring

theorem exists_taoZeroFreeParameter :
    ∃ a : Real, 0 < a ∧
      a * taoCanonicalResidualConstant (20 * a / 21) ≤ 1 / 100 := by
  have hevent : ∀ᶠ a : Real in 𝓝[>] 0,
      a * taoCanonicalResidualConstant (20 * a / 21) < 1 / 100 :=
    (tendsto_order.1
      tendsto_mul_taoCanonicalResidualConstant_scaled_nhdsGT_zero).2
      (1 / 100) (by norm_num)
  obtain ⟨a, hbound, ha⟩ := (hevent.and self_mem_nhdsWithin).exists
  exact ⟨a, ha, hbound.le⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaZeroFreePointwise -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem taoLogFrequency_two_mul (t : Real) :
    taoLogFrequency (2 * t) = 2 * taoLogFrequency t := by
  unfold taoLogFrequency
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)]
  ring

/-- Pointwise high-frequency zero exclusion after all eventual scalar
conditions have been isolated. -/
theorem riemannZeta_ne_zero_of_pointwise_zeroFree_conditions
    {a t β δ : Real} (ha : 0 < a)
    (hsmall : a * taoCanonicalResidualConstant (20 * a / 21) ≤ 1 / 100)
    (hδ : 0 < δ)
    (hpole : ∀ σ : Real, 1 < σ → σ - 1 < δ →
      ‖taoZetaLogDerivative (σ : Complex)‖ ≤ 9 / (8 * (σ - 1)))
    (hnear1 : ∀ U ∈ Set.Icc (taoLogFrequency t - 1)
        (taoLogFrequency t + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius (taoLogFrequency t) / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log (taoLogFrequency t))
    (hnear2 : ∀ U ∈ Set.Icc (taoLogFrequency (2 * t) - 1)
        (taoLogFrequency (2 * t) + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius (taoLogFrequency (2 * t)) / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log (taoLogFrequency (2 * t)))
    (hL1 : 1 < Real.log (taoLogFrequency t))
    (hll1 : 1 ≤ Real.log (Real.log (taoLogFrequency t)))
    (hL2 : 1 < Real.log (taoLogFrequency (2 * t)))
    (hll2 : 1 ≤ Real.log (Real.log (taoLogFrequency (2 * t))))
    (hlogRatio : Real.log (taoLogFrequency (2 * t)) ≤
      (21 / 20 : Real) * Real.log (taoLogFrequency t))
    (hηhalf : a / Real.log (taoLogFrequency (2 * t)) ≤ 1 / 2)
    (hηδ : a / Real.log (taoLogFrequency (2 * t)) < δ)
    (hqhalf1 : taoZeroFreeBaseRadius (taoLogFrequency t) / 4 ≤ 1 / 2)
    (hqhalf2 : taoZeroFreeBaseRadius (taoLogFrequency (2 * t)) / 4 ≤ 1 / 2)
    (hqimag1 : taoZeroFreeBaseRadius (taoLogFrequency t) / 4 < |t|)
    (hqimag2 : taoZeroFreeBaseRadius (taoLogFrequency (2 * t)) / 4 < |2 * t|)
    (hkernelScale :
      4 * (a / Real.log (taoLogFrequency (2 * t)) +
        a / (100 * Real.log (taoLogFrequency t))) ≤
          taoZeroFreeBaseRadius (taoLogFrequency t) / 8)
    (hβ : 1 - a / (100 * Real.log (taoLogFrequency t)) < β) :
    riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  let T : Real := taoLogFrequency t
  let T2 : Real := taoLogFrequency (2 * t)
  let L : Real := Real.log T
  let L2 : Real := Real.log T2
  let amin : Real := 20 * a / 21
  let η : Real := a / L2
  let σ : Real := 1 + η
  let Q : Real := taoCanonicalResidualConstant amin
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num [taoLogFrequency] at hL1
  have hTpos : 0 < T := by simpa only [T] using taoLogFrequency_pos ht
  have hT2pos : 0 < T2 := by
    dsimp only [T2]
    rw [taoLogFrequency_two_mul]
    positivity
  have hLpos : 0 < L := by unfold L; linarith
  have hL2pos : 0 < L2 := by unfold L2; linarith
  have hamin : 0 < amin := by unfold amin; positivity
  have hη : 0 < η := by unfold η; positivity
  have hσ : 1 < σ := by unfold σ; linarith
  have hLleL2 : L ≤ L2 := by
    have hfreq : T ≤ T2 := by
      dsimp only [T2, T]
      rw [taoLogFrequency_two_mul]
      linarith
    exact Real.log_le_log hTpos hfreq
  have hηlower1 : amin / L ≤ η := by
    unfold amin η
    apply (div_le_div_iff₀ hLpos hL2pos).2
    have h := mul_le_mul_of_nonneg_left hlogRatio ha.le
    dsimp only [L, L2] at h ⊢
    nlinarith
  have hηlower2 : amin / L2 ≤ η := by
    unfold amin η
    apply div_le_div_of_nonneg_right (by linarith) hL2pos.le
  obtain ⟨R1, G1, hR1, hSphere1, hG1nz, hexact1, hE1⟩ :=
    exists_taoCanonicalAdjustedResidual_common_shift t η amin hamin hL1 hll1
      hqhalf1 hηhalf hqimag1 (by simpa only [L, η] using hηlower1) hnear1
  obtain ⟨R2, G2, hR2, hSphere2, hG2nz, hexact2, hE2⟩ :=
    exists_taoCanonicalAdjustedResidual_common_shift (2 * t) η amin hamin hL2 hll2
      hqhalf2 hηhalf hqimag2 (by simpa only [L2, η] using hηlower2) hnear2
  intro hzero
  have hβone := taoZetaZero_re_lt_one hzero
  have hβσ : β < σ := by
    have hre := hβone
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
    unfold σ
    linarith
  let d : Real := σ - β
  have hd : 0 < d := by unfold d; linarith
  have hdupper : d < η + a / (100 * L) := by
    unfold d σ
    dsimp only [L] at hβ ⊢
    linarith
  have hquarter : 4 * d ≤ R1 := by
    have hRlower := hR1.1
    dsimp only [d, σ, η, L, L2, T, T2] at hkernelScale hRlower ⊢
    linarith
  have hρU : (β : Complex) + (t : Complex) * Complex.I ∈
      closedBall ((σ : Complex) + (t : Complex) * Complex.I) R1 := by
    rw [mem_closedBall, dist_same_imaginary_part]
    rw [abs_of_pos (by unfold σ; linarith : 0 < σ - β)]
    unfold d at hquarter
    linarith
  have hL0 := hpole σ hσ (by
    simpa only [σ, add_sub_cancel_left, η, L2] using hηδ)
  have hrep := fifteen_div_four_gap_le_sharpRealCenter_and_adjustedResidualNorm
    hσ (show 0 < R1 by
      have hq := taoZeroFreeBaseRadius_pos hL1
      linarith [hR1.1]) (show 0 < R2 by
      have hq := taoZeroFreeBaseRadius_pos hL2
      linarith [hR2.1])
    (closedBall_avoids_one_of_radius_lt_abs_imaginary (hR1.2.trans hqimag1))
    (closedBall_avoids_one_of_radius_lt_abs_imaginary (hR2.2.trans hqimag2))
    hβσ hzero hρU hquarter hL0
    (E1 := logDeriv G1 ((σ : Complex) + (t : Complex) * Complex.I))
    (E2 := logDeriv G2 ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I))
    (by simpa only [σ, η] using hexact1)
    (by simpa only [σ, η] using hexact2)
  have hQ : 0 ≤ Q := by
    unfold Q taoCanonicalResidualConstant
    have hlog2 := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
    have haminv : 0 ≤ 1 / amin := by positivity
    have hloga := Real.log_nonneg (by linarith : (1 : Real) ≤ 1 + 1 / amin)
    positivity
  have hQbound : Q ≤ 1 / (100 * a) := by
    have hs := hsmall
    change a * Q ≤ 1 / 100 at hs
    calc
      Q ≤ (1 / 100) / a := (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hs)
      _ = 1 / (100 * a) := by field_simp [ha.ne']
  have hE1' :
      ‖logDeriv G1 ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤ Q * L := by
    simpa only [Q, amin, L, σ, η] using hE1
  have hE2' :
      ‖logDeriv G2 ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)‖ ≤
        Q * L2 := by
    simpa only [Q, amin, L2, σ, η] using hE2
  have hE1upper :
      4 * ‖logDeriv G1 ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
        4 * (1 / (100 * a)) * L := by
    have hQL : Q * L ≤ (1 / (100 * a)) * L :=
      mul_le_mul_of_nonneg_right hQbound hLpos.le
    nlinarith
  have hE2upper :
      ‖logDeriv G2 ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)‖ ≤
        (1 / (100 * a)) * ((21 / 20 : Real) * L) := by
    exact hE2'.trans ((mul_le_mul_of_nonneg_left hlogRatio hQ).trans
      (mul_le_mul_of_nonneg_right hQbound (by positivity : 0 ≤ (21 / 20 : Real) * L)))
  have hpoleEq : 27 / (8 * (σ - 1)) = 27 * L2 / (8 * a) := by
    unfold σ η
    field_simp [ha.ne', hL2pos.ne']
    ring
  rw [hpoleEq] at hrep
  have hrepUpper : 15 / (4 * d) ≤
      (567 / (160 * a) + 101 / (2000 * a)) * L := by
    have hpoleUpper : 27 * L2 / (8 * a) ≤ 567 * L / (160 * a) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 8 * a)
        (by positivity : 0 < 160 * a)).2
      nlinarith
    have := hrep.trans (add_le_add (add_le_add hpoleUpper hE1upper) hE2upper)
    dsimp only [d] at this ⊢
    convert this using 1 <;> ring
  have hηupper : η ≤ a / L := by
    unfold η
    exact div_le_div_of_nonneg_left ha.le hLpos hLleL2
  have hd101 : d < 101 * a / (100 * L) := by
    calc
      d < η + a / (100 * L) := hdupper
      _ ≤ a / L + a / (100 * L) := add_le_add hηupper le_rfl
      _ = 101 * a / (100 * L) := by ring
  have hinv := one_div_lt_one_div_of_lt hd (by
    exact hd101)
  have hlower : (375 / (101 * a)) * L < 15 / (4 * d) := by
    calc
      (375 / (101 * a)) * L =
          (15 / 4) * (1 / (101 * a / (100 * L))) := by
        field_simp [ha.ne', hLpos.ne']
        ring
      _ < (15 / 4) * (1 / d) :=
        mul_lt_mul_of_pos_left hinv (by norm_num : (0 : Real) < 15 / 4)
      _ = 15 / (4 * d) := by ring
  have hnumeric :
      (567 / (160 * a) + 101 / (2000 * a)) * L <
        (375 / (101 * a)) * L := by
    have hLa : 0 < L / a := div_pos hLpos ha
    have hcoeff : (567 / 160 : Real) + 101 / 2000 < 375 / 101 := by norm_num
    calc
      (567 / (160 * a) + 101 / (2000 * a)) * L =
          ((567 / 160 : Real) + 101 / 2000) * (L / a) := by
        field_simp [ha.ne']
      _ < (375 / 101 : Real) * (L / a) :=
        mul_lt_mul_of_pos_right hcoeff hLa
      _ = (375 / (101 * a)) * L := by
        field_simp [ha.ne']
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaZeroFreeRegion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- A genuine de la Vallee Poussin zero-free region for canonical
`riemannZeta`, obtained from the completed Littlewood/Borel/3-4-1
chain. The constants are absolute existential witnesses. -/
theorem exists_riemannZeta_zero_free_region_log :
    ∃ c T₀ : Real, 0 < c ∧ ∀ (t β : Real),
      T₀ ≤ taoLogFrequency t →
      1 - c / Real.log (taoLogFrequency t) < β →
      riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨a, ha, hsmall⟩ := exists_taoZeroFreeParameter
  obtain ⟨δ, hδ, hpole⟩ := exists_norm_taoZetaLogDerivative_real_le_nine_eighth
  obtain ⟨Tnear, hnear⟩ := exists_taoNearbyFrequencyThreshold
  let c : Real := a / 100
  have hc : 0 < c := by unfold c; positivity
  have hevent : ∀ᶠ T : Real in atTop,
      Tnear ≤ T ∧ Tnear ≤ 2 * T ∧ 1 ≤ T ∧
      1 < Real.log T ∧
      max 1 (4000 * a) ≤ Real.log (Real.log T) ∧
      20 * Real.log 2 ≤ Real.log T ∧
      max (2 * a) (a / δ) ≤ Real.log T := by
    filter_upwards [eventually_ge_atTop Tnear,
      eventually_ge_atTop (Tnear / 2), eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
        (max 1 (4000 * a)),
      Real.tendsto_log_atTop.eventually_ge_atTop (20 * Real.log 2),
      Real.tendsto_log_atTop.eventually_ge_atTop (max (2 * a) (a / δ))]
      with T hnear1 hnear2 hT1 hL hll hratio hshift
    exact ⟨hnear1, by linarith, hT1, hL, hll, hratio, hshift⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨c, T₀, hc, fun t β ht hβ => ?_⟩
  let T : Real := taoLogFrequency t
  let T2 : Real := taoLogFrequency (2 * t)
  let L : Real := Real.log T
  let L2 : Real := Real.log T2
  let l : Real := Real.log L
  obtain ⟨hnearT, hnearT2, hT1, hL, hllMax, hratio, hshift⟩ :=
    hT₀ T (by simpa only [T] using ht)
  have htne : t ≠ 0 := by
    intro ht0
    subst t
    norm_num [T, taoLogFrequency] at hL
  have hTpos : 0 < T := by simpa only [T] using taoLogFrequency_pos htne
  have hT2eq : T2 = 2 * T := by
    unfold T2 T
    exact taoLogFrequency_two_mul t
  have hT2pos : 0 < T2 := by rw [hT2eq]; positivity
  have hLpos : 0 < L := by unfold L; linarith
  have hL2pos : 0 < L2 := by unfold L2; exact Real.log_pos (by
    rw [hT2eq]
    nlinarith)
  have hL2eq : L2 = L + Real.log 2 := by
    unfold L2 L
    rw [hT2eq, Real.log_mul (by norm_num : (2 : Real) ≠ 0) hTpos.ne']
    ring
  have hLleL2 : L ≤ L2 := by
    rw [hL2eq]
    exact le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
  have hLratio : L2 ≤ (21 / 20 : Real) * L := by
    rw [hL2eq]
    linarith
  have hll1 : 1 ≤ Real.log L := by

    exact (le_max_left _ _).trans hllMax
  have hll2 : 1 ≤ Real.log L2 := by
    exact hll1.trans (Real.log_le_log hLpos hLleL2)
  have hL1strict : 1 < L := by simpa only [L] using hL
  have hL2strict : 1 < L2 := hL1strict.trans_le hLleL2
  have hnear1 : ∀ U ∈ Set.Icc (T - 1) (T + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius T / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log T :=
    fun U hU => hnear T U hnearT hU
  have hnear2 : ∀ U ∈ Set.Icc (T2 - 1) (T2 + 1),
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius T2 / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log T2 :=
    fun U hU => hnear T2 U (by rw [hT2eq]; exact hnearT2) hU
  have hqsmall1 := taoZeroFreeBaseRadius_quarter_le_one_div_four_hundred
    (T := T) hL1strict hll1
  have hqsmall2 := taoZeroFreeBaseRadius_quarter_le_one_div_four_hundred
    (T := T2) hL2strict hll2
  have hqhalf1 : taoZeroFreeBaseRadius T / 4 ≤ 1 / 2 :=
    hqsmall1.trans (by norm_num)
  have hqhalf2 : taoZeroFreeBaseRadius T2 / 4 ≤ 1 / 2 :=
    hqsmall2.trans (by norm_num)
  have habs : |t| = (2 * Real.pi) * T := by
    unfold T taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have habs2 : |2 * t| = (2 * Real.pi) * T2 := by
    unfold T2 taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hqimag1 : taoZeroFreeBaseRadius T / 4 < |t| := by
    rw [habs]
    nlinarith [Real.pi_gt_three]
  have hqimag2 : taoZeroFreeBaseRadius T2 / 4 < |2 * t| := by
    rw [habs2]
    nlinarith [Real.pi_gt_three]
  have hηhalf : a / L2 ≤ 1 / 2 := by
    apply (div_le_iff₀ hL2pos).2
    have ha2 : 2 * a ≤ L := (le_max_left _ _).trans hshift
    nlinarith
  have hηδ : a / L2 < δ := by
    have haδ : a / δ ≤ L := (le_max_right _ _).trans hshift
    have haL : a ≤ δ * L := by
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp haδ
    have hLL2 : L < L2 := by
      rw [hL2eq]
      exact lt_add_of_pos_right _ (Real.log_pos (by norm_num))
    have hmul : δ * L < δ * L2 := mul_lt_mul_of_pos_left hLL2 hδ
    exact (div_lt_iff₀ hL2pos).2 (haL.trans_lt hmul)
  have hlLarge : 4000 * a ≤ l := by
    dsimp only [l]
    exact (le_max_right _ _).trans hllMax
  have hkernelScale :
      4 * (a / L2 + a / (100 * L)) ≤ taoZeroFreeBaseRadius T / 8 := by
    have hηupper : a / L2 ≤ a / L :=
      div_le_div_of_nonneg_left ha.le hLpos hLleL2
    unfold taoZeroFreeBaseRadius
    change 4 * (a / L2 + a / (100 * L)) ≤ l / (100 * L) / 8
    have hleft : 4 * (a / L2 + a / (100 * L)) ≤
        4 * (a / L + a / (100 * L)) := mul_le_mul_of_nonneg_left
      (add_le_add hηupper le_rfl) (by norm_num)
    apply hleft.trans
    rw [div_div]
    apply (le_div_iff₀ (by positivity : 0 < (100 * L) * 8)).2
    field_simp [hLpos.ne']
    nlinarith
  apply riemannZeta_ne_zero_of_pointwise_zeroFree_conditions ha hsmall hδ hpole
    (by simpa only [T] using hnear1) (by simpa only [T2] using hnear2)
    (by simpa only [T, L] using hL1strict) (by simpa only [T, L, l] using hll1)
    (by simpa only [T2, L2] using hL2strict) (by simpa only [T2, L2] using hll2)
    (by simpa only [T, T2, L, L2] using hLratio)
    (by simpa only [T2, L2] using hηhalf) (by simpa only [T2, L2] using hηδ)
    (by simpa only [T] using hqhalf1) (by simpa only [T2] using hqhalf2)
    (by simpa only [T] using hqimag1) (by simpa only [T2] using hqimag2)
    (by simpa only [T, T2, L, L2] using hkernelScale)
    (by simpa only [c, T, L, div_div] using hβ)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaGlobalZeroFree -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem exists_pos_le_on_finset
    {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Real)
    (hf : ∀ x ∈ S, 0 < f x) :
    ∃ g : Real, 0 < g ∧ ∀ x ∈ S, g ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert x S hx ih =>
      obtain ⟨g, hg, hgle⟩ := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
      refine ⟨min g (f x), lt_min hg (hf x (by simp)), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hgle y hy)

theorem exists_bounded_frequency_zeta_zero_free_strip
    (H : Real) (hH : 0 ≤ H) :
    ∃ g : Real, 0 < g ∧ ∀ (t β : Real),
      taoLogFrequency t ≤ H → 1 - g < β →
      riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  let B : Real := 1 + 2 * Real.pi * H
  let S := taoZetaZerosInClosedBall 0 B
  obtain ⟨g, hg, hgle⟩ := exists_pos_le_on_finset S
    (fun ρ => 1 - ρ.re) (fun ρ hρ => by
      have hz := (mem_taoZetaZerosInClosedBall.mp hρ).2
      linarith [taoZetaZero_re_lt_one hz])
  let g0 : Real := min 1 g
  have hg0 : 0 < g0 := lt_min (by norm_num) hg
  refine ⟨g0, hg0, fun t β ht hβ => ?_⟩
  intro hzero
  have hβlt : β < 1 := by
    have := taoZetaZero_re_lt_one hzero
    simpa using this
  have hβpos : 0 < β := by
    have hg01 : g0 ≤ 1 := min_le_left _ _
    linarith
  have habsβ : |β| ≤ 1 := by rw [abs_of_pos hβpos]; exact hβlt.le
  have habst : |t| ≤ 2 * Real.pi * H := by
    unfold taoLogFrequency at ht
    have hpi : 0 < 2 * Real.pi := by positivity
    simpa only [mul_comm] using (div_le_iff₀ hpi).mp ht
  have hnorm : ‖(β : Complex) + (t : Complex) * Complex.I‖ ≤ B := by
    calc
      _ ≤ ‖(β : Complex)‖ + ‖(t : Complex) * Complex.I‖ := norm_add_le _ _
      _ = |β| + |t| := by simp
      _ ≤ 1 + 2 * Real.pi * H := add_le_add habsβ habst
      _ = B := rfl
  have hmem : (β : Complex) + (t : Complex) * Complex.I ∈ S := by
    unfold S
    rw [mem_taoZetaZerosInClosedBall]
    constructor
    · rw [dist_zero_right]
      exact hnorm
    · exact hzero
  have hgap := hgle ((β : Complex) + (t : Complex) * Complex.I) hmem
  have hg0g : g0 ≤ g := min_le_right _ _
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hgap
  linarith

def taoPNTFrequency (t : Real) : Real := 3 + |t|

theorem taoPNTFrequency_gt_one (t : Real) : 1 < taoPNTFrequency t := by
  unfold taoPNTFrequency
  linarith [abs_nonneg t]

theorem exists_riemannZeta_global_zero_free_region_log :
    ∃ c : Real, 0 < c ∧ ∀ (t β : Real),
      1 - c / Real.log (taoPNTFrequency t) < β →
      riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨ch, H, hch, hhigh⟩ := exists_riemannZeta_zero_free_region_log
  let H0 : Real := max H 2
  have hH0 : 0 ≤ H0 := by unfold H0; linarith [le_max_right H 2]
  obtain ⟨gl, hgl, hlow⟩ := exists_bounded_frequency_zeta_zero_free_strip H0 hH0
  let c : Real := min ch (gl * Real.log 3)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min hch (mul_pos hgl hlog3)
  refine ⟨c, hc, fun t β hβ => ?_⟩
  by_cases ht : H0 ≤ taoLogFrequency t
  · apply hhigh t β ((le_max_left H 2).trans ht)
    have hTtwo : 2 ≤ taoLogFrequency t := (le_max_right H 2).trans ht
    have hTpos : 0 < taoLogFrequency t := by linarith
    have hlogT : 0 < Real.log (taoLogFrequency t) := by
      exact Real.log_pos (by linarith)
    have hfreqCompare : taoLogFrequency t ≤ taoPNTFrequency t := by
      unfold taoLogFrequency taoPNTFrequency
      have hden : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      have := div_le_self (abs_nonneg t) hden
      linarith
    have hlogCompare : Real.log (taoLogFrequency t) ≤
        Real.log (taoPNTFrequency t) := Real.log_le_log hTpos hfreqCompare
    have hcch : c ≤ ch := min_le_left _ _
    have hfrac : c / Real.log (taoPNTFrequency t) ≤
        ch / Real.log (taoLogFrequency t) := by
      calc
        c / Real.log (taoPNTFrequency t) ≤ ch / Real.log (taoPNTFrequency t) :=
          div_le_div_of_nonneg_right hcch
            (Real.log_pos (taoPNTFrequency_gt_one t)).le
        _ ≤ ch / Real.log (taoLogFrequency t) :=
          div_le_div_of_nonneg_left hch.le hlogT hlogCompare
    linarith
  · have hbounded : taoLogFrequency t ≤ H0 := le_of_not_ge ht
    apply hlow t β hbounded
    have hlogF : Real.log 3 ≤ Real.log (taoPNTFrequency t) :=
      Real.log_le_log (by norm_num) (by unfold taoPNTFrequency; linarith [abs_nonneg t])
    have hcgl : c ≤ gl * Real.log 3 := min_le_right _ _
    have hfrac : c / Real.log (taoPNTFrequency t) ≤ gl := by
      apply (div_le_iff₀ (Real.log_pos (taoPNTFrequency_gt_one t))).2
      have := mul_le_mul_of_nonneg_left hlogF hgl.le
      linarith
    linarith

theorem exists_riemannZeta_zero_free_rectangles :
    ∃ c : Real, 0 < c ∧ ∀ (H t β : Real), 0 ≤ H → |t| ≤ H →
      1 - c / Real.log (3 + H) < β →
      riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨c, hc, hglobal⟩ := exists_riemannZeta_global_zero_free_region_log
  refine ⟨c, hc, fun H t β hH ht hβ => hglobal t β ?_⟩
  have hlocal : taoPNTFrequency t ≤ 3 + H := by
    unfold taoPNTFrequency
    linarith
  have hlogLocal : Real.log (taoPNTFrequency t) ≤ Real.log (3 + H) :=
    Real.log_le_log (by unfold taoPNTFrequency; linarith [abs_nonneg t]) hlocal
  have hlogPos : 0 < Real.log (taoPNTFrequency t) :=
    Real.log_pos (taoPNTFrequency_gt_one t)
  have hlogH : 0 < Real.log (3 + H) := Real.log_pos (by linarith)
  have hfrac : c / Real.log (3 + H) ≤ c / Real.log (taoPNTFrequency t) :=
    div_le_div_of_nonneg_left hc.le hlogPos hlogLocal
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronRieszKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


def taoRieszCutoff (x : Real) : Complex :=
  Set.indicator (Set.Ioc (0 : Real) 1) (fun x => ((1 - x : Real) : Complex)) x

def taoRieszMellinKernel (s : Complex) : Complex := 1 / (s * (s + 1))

theorem hasMellin_taoRieszCutoff {s : Complex} (hs : 0 < s.re) :
    HasMellin taoRieszCutoff s (taoRieszMellinKernel s) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : Complex) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at hsub
  convert hsub using 1
  · funext x
    unfold taoRieszCutoff
    by_cases hx : x ∈ Set.Ioc (0 : Real) 1
    · simp only [Set.indicator_of_mem hx]
      simp
    · simp only [Set.indicator_of_notMem hx, sub_zero]
  · unfold taoRieszMellinKernel
    have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    field_simp [hs0, hs1]
    ring

theorem continuousAt_taoRieszCutoff {x : Real} (hx : 0 < x) :
    ContinuousAt taoRieszCutoff x := by
  have heq : taoRieszCutoff =ᶠ[nhds x]
      (fun y : Real => ((max 0 (1 - y) : Real) : Complex)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold taoRieszCutoff
    by_cases hy1 : y ≤ 1
    · rw [Set.indicator_of_mem]
      · rw [max_eq_right]
        linarith
      · exact ⟨hy, hy1⟩
    · rw [Set.indicator_of_notMem]
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hy1))]
        norm_num
      · intro hmem
        exact hy1 hmem.2
  exact (by fun_prop : ContinuousAt (fun y : Real =>
    ((max 0 (1 - y) : Real) : Complex)) x).congr_of_eventuallyEq heq

theorem verticalIntegrable_taoRieszMellinKernel {σ : Real} (hσ : 0 < σ) :
    Complex.VerticalIntegrable taoRieszMellinKernel σ := by
  let C : Real := max 1 (1 / σ ^ 2)
  have hC : 0 ≤ C := le_max_left 1 _ |>.trans' zero_le_one
  have hmajor : Integrable (fun y : Real => C * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  apply hmajor.mono'
  · have hd : Continuous (fun y : Real =>
        (((σ : Complex) + (y : Complex) * I) *
          (((σ : Complex) + (y : Complex) * I) + 1))) := by fun_prop
    have hn : ∀ y : Real,
        (((σ : Complex) + (y : Complex) * I) *
          (((σ : Complex) + (y : Complex) * I) + 1)) ≠ 0 := by
      intro y
      apply mul_ne_zero
      · intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      · intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
    unfold taoRieszMellinKernel
    exact (continuous_const.div hd hn).aestronglyMeasurable
  · filter_upwards with y
    let z : Complex := (σ : Complex) + (y : Complex) * I
    have hzNormSq : ‖z‖ ^ 2 = σ ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm]
      simp [z, normSq_apply]
      ring
    have hplus : ‖z‖ ≤ ‖z + 1‖ := by
      apply (sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z + 1))).mp
      rw [Complex.sq_norm, Complex.sq_norm]
      simp [z, normSq_apply]
      nlinarith
    have hdenpos : 0 < ‖z‖ * ‖z + 1‖ := by
      have hz : z ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp [z] at hre
        linarith
      have hz1 : z + 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp [z] at hre
        linarith
      positivity
    have hfirst : ‖taoRieszMellinKernel z‖ ≤ 1 / (σ ^ 2 + y ^ 2) := by
      unfold taoRieszMellinKernel
      rw [norm_div, norm_one, norm_mul]
      exact one_div_le_one_div_of_le (by positivity : 0 < σ ^ 2 + y ^ 2) (calc
          σ ^ 2 + y ^ 2 = ‖z‖ ^ 2 := hzNormSq.symm
          _ ≤ ‖z‖ * ‖z + 1‖ := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_left hplus (norm_nonneg z))
    have hsecond : 1 / (σ ^ 2 + y ^ 2) ≤ C * (1 + y ^ 2)⁻¹ := by
      by_cases hσ1 : 1 ≤ σ ^ 2
      · have hden : 1 + y ^ 2 ≤ σ ^ 2 + y ^ 2 := by linarith
        have hinv := one_div_le_one_div_of_le (by positivity : 0 < 1 + y ^ 2) hden
        have hC1 : 1 ≤ C := le_max_left _ _
        calc
          _ ≤ 1 / (1 + y ^ 2) := hinv
          _ ≤ C * (1 + y ^ 2)⁻¹ := by
            rw [one_div]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1
              (inv_nonneg.mpr (by positivity : 0 ≤ 1 + y ^ 2))
      · have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
        have hσle : σ ^ 2 < 1 := lt_of_not_ge hσ1
        have hCeq : C = 1 / σ ^ 2 := max_eq_right (by
          exact (le_div_iff₀ hσsq).2 (by nlinarith))
        rw [hCeq]
        rw [show 1 / σ ^ 2 * (1 + y ^ 2)⁻¹ =
          1 / (σ ^ 2 * (1 + y ^ 2)) by field_simp [hσsq.ne']]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [sq_nonneg y])
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (inv_nonneg.mpr (by positivity)))]
      using hfirst.trans hsecond

theorem taoRiesz_mellin_inversion {σ x : Real} (hσ : 0 < σ) (hx : 0 < x) :
    mellinInv σ taoRieszMellinKernel x = taoRieszCutoff x := by
  have hm := hasMellin_taoRieszCutoff (s := (σ : Complex)) (by simpa using hσ)
  have hpoint (y : Real) : mellin taoRieszCutoff
      ((σ : Complex) + (y : Complex) * I) =
      taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I) :=
    (hasMellin_taoRieszCutoff (s := ((σ : Complex) + (y : Complex) * I))
      (by simp [hσ])).2
  have hvert : Complex.VerticalIntegrable (mellin taoRieszCutoff) σ := by
    unfold Complex.VerticalIntegrable
    have heq : (fun y : Real => mellin taoRieszCutoff
        ((σ : Complex) + (y : Complex) * I)) =
        (fun y : Real => taoRieszMellinKernel
          ((σ : Complex) + (y : Complex) * I)) := funext hpoint
    rw [heq]
    exact verticalIntegrable_taoRieszMellinKernel hσ
  have hInv := mellinInv_mellin_eq σ taoRieszCutoff hx hm.1 hvert
    (continuousAt_taoRieszCutoff hx)
  have hinvEq : mellinInv σ (mellin taoRieszCutoff) x =
      mellinInv σ taoRieszMellinKernel x := by
    unfold mellinInv
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    rw [hpoint]
  rw [← hinvEq]
  exact hInv

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronRieszSum -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex
open scoped ArithmeticFunction BigOperators


def taoVonMangoldtRieszSum (x : Real) : Complex :=
  ∑ n ∈ Finset.range (Nat.ceil x + 1),
    (ArithmeticFunction.vonMangoldt n : Complex) * taoRieszCutoff (n / x)

theorem taoRieszCutoff_eq_zero_of_one_le {y : Real} (hy : 1 ≤ y) :
    taoRieszCutoff y = 0 := by
  unfold taoRieszCutoff
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp
  · rw [Set.indicator_of_notMem]
    intro h
    exact (not_le_of_gt hy) h.2

theorem taoVonMangoldtRiesz_tsum_eq (x : Real) (hx : 0 < x) :
    (∑' n : Nat,
      (ArithmeticFunction.vonMangoldt n : Complex) * taoRieszCutoff (n / x)) =
      taoVonMangoldtRieszSum x := by
  unfold taoVonMangoldtRieszSum
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have hxceil : x ≤ (Nat.ceil x : Real) := Nat.le_ceil x
  have hceiln : (Nat.ceil x : Real) + 1 ≤ (n : Real) := by exact_mod_cast hn
  have hxn : x < (n : Real) := by linarith
  have hy : 1 ≤ (n : Real) / x := by
    exact (le_div_iff₀ hx).2 (by simpa only [one_mul] using hxn.le)
  rw [taoRieszCutoff_eq_zero_of_one_le hy, mul_zero]

theorem taoVonMangoldtRiesz_term_mellinInv
    {σ x : Real} (hσ : 0 < σ) (hx : 0 < x) (n : Nat) :
    (ArithmeticFunction.vonMangoldt n : Complex) * taoRieszCutoff (n / x) =
      (ArithmeticFunction.vonMangoldt n : Complex) *
        mellinInv σ taoRieszMellinKernel (n / x) := by
  by_cases hn : n = 0
  · subst n
    simp [ArithmeticFunction.vonMangoldt_apply]
  · have hnx : 0 < (n : Real) / x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
    rw [taoRiesz_mellin_inversion hσ hnx]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronRieszInterchange -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Complex
open scoped ArithmeticFunction BigOperators


def taoRieszPerronTerm (σ x : Real) (n : Nat) (y : Real) : Complex :=
  (ArithmeticFunction.vonMangoldt n : Complex) *
    (((n : Real) / x : Complex) ^
      (-((σ : Complex) + (y : Complex) * I))) *
    taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)

theorem norm_taoRieszPerronTerm {σ x : Real} (hx : 0 < x)
    {n : Nat} (hn : 0 < n) (y : Real) :
    ‖taoRieszPerronTerm σ x n y‖ =
      ArithmeticFunction.vonMangoldt n * ((n : Real) / x) ^ (-σ) *
        ‖taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)‖ := by
  unfold taoRieszPerronTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hbase : 0 < (n : Real) / x := div_pos (by exact_mod_cast hn) hx
  have hcast : (((n : Real) : Complex) / (x : Complex)) =
      (((n : Real) / x : Real) : Complex) := by push_cast; rfl
  rw [hcast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hbase]
  simp

theorem integrable_taoRieszPerronTerm {σ x : Real}
    (hσ : 0 < σ) (hx : 0 < x) (n : Nat) :
    Integrable (taoRieszPerronTerm σ x n) := by
  by_cases hn0 : n = 0
  · subst n
    have hzero : taoRieszPerronTerm σ x 0 = 0 := by
      funext y
      unfold taoRieszPerronTerm
      simp
    rw [hzero]
    exact integrable_zero _ _ _
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let A : Real := ArithmeticFunction.vonMangoldt n * ((n : Real) / x) ^ (-σ)
    have hA : 0 ≤ A := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (by positivity) _)
    have hk : Integrable (fun y : Real =>
        taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)) :=
      verticalIntegrable_taoRieszMellinKernel hσ
    have hmajor := hk.norm.const_mul A
    apply hmajor.mono'
    · have hp : Continuous (fun y : Real =>
          (((n : Real) / x : Complex) ^
            (-((σ : Complex) + (y : Complex) * I)))) := by
        have hb : ((n : Real) : Complex) / (x : Complex) ≠ 0 := by
          apply div_ne_zero
          · exact_mod_cast (show (n : Real) ≠ 0 by positivity)
          · exact_mod_cast hx.ne'
        have hexp : Continuous (fun y : Real =>
            -((σ : Complex) + (y : Complex) * I)) := by fun_prop
        exact hexp.const_cpow (Or.inl hb)
      have hd : Continuous (fun y : Real =>
          (((σ : Complex) + (y : Complex) * I) *
            (((σ : Complex) + (y : Complex) * I) + 1))) := by fun_prop
      have hdn : ∀ y : Real,
          (((σ : Complex) + (y : Complex) * I) *
            (((σ : Complex) + (y : Complex) * I) + 1)) ≠ 0 := by
        intro y
        apply mul_ne_zero
        · intro h
          have hre := congrArg Complex.re h
          simp at hre
          linarith
        · intro h
          have hre := congrArg Complex.re h
          simp at hre
          linarith
      have hkcont : Continuous (fun y : Real =>
          taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)) := by
        unfold taoRieszMellinKernel
        exact continuous_const.div hd hdn
      exact ((continuous_const.mul hp).mul hkcont).aestronglyMeasurable
    · filter_upwards with y
      simpa only [A] using (norm_taoRieszPerronTerm hx hn y).le

theorem integral_norm_taoRieszPerronTerm {σ x : Real}
    (hσ : 0 < σ) (hx : 0 < x) {n : Nat} (hn : 0 < n) :
    (∫ y : Real, ‖taoRieszPerronTerm σ x n y‖) =
      (ArithmeticFunction.vonMangoldt n * ((n : Real) / x) ^ (-σ)) *
        ∫ y : Real, ‖taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)‖ := by
  have hfun : (fun y : Real => ‖taoRieszPerronTerm σ x n y‖) =
      fun (y : Real) => (ArithmeticFunction.vonMangoldt n * ((n : Real) / x) ^ (-σ)) *
        ‖taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)‖ := by
    funext y
    exact norm_taoRieszPerronTerm hx hn y
  rw [hfun, integral_const_mul]

theorem summable_taoRieszPerronCoefficient {σ x : Real}
    (hσ : 1 < σ) (hx : 0 < x) :
    Summable (fun n : Nat =>
      ArithmeticFunction.vonMangoldt n * ((n : Real) / x) ^ (-σ)) := by
  have hσc : 1 < ((σ : Real) : Complex).re := by simpa using hσ
  have hs : Summable (LSeries.term
      (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
      (σ : Complex)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσc
  have hscaled := hs.norm.mul_left (x ^ σ)
  refine hscaled.congr ?_
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : 0 < (n : Real) := by exact_mod_cast hn
    rw [LSeries.norm_term_eq]
    simp only [if_neg hn0, Complex.ofReal_re]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [Real.div_rpow hnR.le hx.le, Real.rpow_neg hnR.le,
      Real.rpow_neg hx.le]
    field_simp [(Real.rpow_pos_of_pos hnR σ).ne',
      (Real.rpow_pos_of_pos hx σ).ne']
    <;> ring

theorem summable_integral_norm_taoRieszPerronTerm {σ x : Real}
    (hσ : 1 < σ) (hx : 0 < x) :
    Summable (fun n : Nat => ∫ y : Real, ‖taoRieszPerronTerm σ x n y‖) := by
  have hcoeff := summable_taoRieszPerronCoefficient hσ hx
  have hscaled := hcoeff.mul_right
    (∫ y : Real, ‖taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)‖)
  refine hscaled.congr ?_
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp [taoRieszPerronTerm]
  · exact (integral_norm_taoRieszPerronTerm (by linarith) hx
      (Nat.pos_of_ne_zero hn0)).symm

theorem tsum_integral_taoRieszPerronTerm {σ x : Real}
    (hσ : 1 < σ) (hx : 0 < x) :
    (∑' n : Nat, ∫ y : Real, taoRieszPerronTerm σ x n y) =
      ∫ y : Real, ∑' n : Nat, taoRieszPerronTerm σ x n y := by
  exact integral_tsum_of_summable_integral_norm
    (fun n => integrable_taoRieszPerronTerm (by linarith) hx n)
    (summable_integral_norm_taoRieszPerronTerm hσ hx)

theorem tsum_taoRieszPerronTerm_eq {σ x y : Real}
    (hσ : 1 < σ) (hx : 0 < x) :
    (∑' n : Nat, taoRieszPerronTerm σ x n y) =
      taoZetaLogDerivative ((σ : Complex) + (y : Complex) * I) *
        (x : Complex) ^ ((σ : Complex) + (y : Complex) * I) *
        taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I) := by
  let s : Complex := (σ : Complex) + (y : Complex) * I
  have hsre : 1 < s.re := by simp [s, hσ]
  have hsum : Summable (LSeries.term
      (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hsre
  rw [taoZetaLogDerivative_eq_vonMangoldtLSeries hsre]
  unfold LSeries
  change (∑' n : Nat, taoRieszPerronTerm σ x n y) =
    (∑' n : Nat, LSeries.term
      (fun m => (ArithmeticFunction.vonMangoldt m : Complex)) s n) *
      (x : Complex) ^ s * taoRieszMellinKernel s
  rw [mul_assoc]
  rw [← hsum.tsum_mul_right
    ((x : Complex) ^ s * taoRieszMellinKernel s)]
  apply tsum_congr
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp [taoRieszPerronTerm]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : 0 < (n : Real) := by exact_mod_cast hn
    have hbase : (((n : Real) : Complex) / (x : Complex)) =
        ((n : Real) : Complex) * (((1 / x : Real)) : Complex) := by
      push_cast
      field_simp [hx.ne']
    have hxinv : (((1 / x : Real)) : Complex) = (x : Complex)⁻¹ := by
      push_cast
      simp [one_div]
    have hxarg : (x : Complex).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]
      exact ne_of_lt Real.pi_pos
    have hone : (((1 / x : Real)) : Complex) ^ (-s) =
        (x : Complex) ^ s := by
      rw [hxinv, Complex.inv_cpow_eq_ite, if_neg hxarg,
        Complex.cpow_neg, inv_inv]
    have hnneg : (((n : Real) : Complex) ^ (-s)) =
        (((n : Real) : Complex) ^ s)⁻¹ :=
      Complex.cpow_neg _ _
    unfold taoRieszPerronTerm
    rw [LSeries.term_of_ne_zero hn0, show
      (-((σ : Complex) + (y : Complex) * I)) = -s by rfl,
      hbase, Complex.mul_cpow_ofReal_nonneg hnR.le
        (le_of_lt (one_div_pos.mpr hx)), hnneg, hone]
    simp only [Complex.ofReal_natCast, div_eq_mul_inv]
    ring

theorem taoVonMangoldt_mellinInv_eq_integral_perronTerm
    {σ x : Real} (n : Nat) :
    (ArithmeticFunction.vonMangoldt n : Complex) *
        mellinInv σ taoRieszMellinKernel (n / x) =
      ((1 / (2 * Real.pi) : Real) : Complex) *
        ∫ y : Real, taoRieszPerronTerm σ x n y := by
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul]
  calc
    (ArithmeticFunction.vonMangoldt n : Complex) *
        (((1 / (2 * Real.pi) : Real) : Complex) *
          ∫ y : Real, ((n / x : Real) : Complex) ^
            (-((σ : Complex) + (y : Complex) * I)) *
              taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)) =
      ((1 / (2 * Real.pi) : Real) : Complex) *
        ((ArithmeticFunction.vonMangoldt n : Complex) *
          ∫ y : Real, ((n / x : Real) : Complex) ^
            (-((σ : Complex) + (y : Complex) * I)) *
              taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)) := by ring
    _ = ((1 / (2 * Real.pi) : Real) : Complex) *
        ∫ y : Real, (ArithmeticFunction.vonMangoldt n : Complex) *
          (((n / x : Real) : Complex) ^
            (-((σ : Complex) + (y : Complex) * I)) *
              taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I)) := by
      rw [integral_const_mul]
    _ = ((1 / (2 * Real.pi) : Real) : Complex) *
        ∫ y : Real, taoRieszPerronTerm σ x n y := by
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      unfold taoRieszPerronTerm
      push_cast
      ring

theorem taoVonMangoldtRieszSum_perron_identity
    {σ x : Real} (hσ : 1 < σ) (hx : 0 < x) :
    taoVonMangoldtRieszSum x =
      ((1 / (2 * Real.pi) : Real) : Complex) *
        ∫ y : Real,
          taoZetaLogDerivative ((σ : Complex) + (y : Complex) * I) *
            (x : Complex) ^ ((σ : Complex) + (y : Complex) * I) *
            taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I) := by
  calc
    taoVonMangoldtRieszSum x =
        ∑' n : Nat, (ArithmeticFunction.vonMangoldt n : Complex) *
          taoRieszCutoff (n / x) := (taoVonMangoldtRiesz_tsum_eq x hx).symm
    _ = ∑' n : Nat, (ArithmeticFunction.vonMangoldt n : Complex) *
          mellinInv σ taoRieszMellinKernel (n / x) := by
      apply tsum_congr
      intro n
      exact taoVonMangoldtRiesz_term_mellinInv (by linarith) hx n
    _ = ∑' n : Nat, ((1 / (2 * Real.pi) : Real) : Complex) *
          ∫ y : Real, taoRieszPerronTerm σ x n y := by
      apply tsum_congr
      intro n
      exact taoVonMangoldt_mellinInv_eq_integral_perronTerm n
    _ = ((1 / (2 * Real.pi) : Real) : Complex) *
          ∑' n : Nat, ∫ y : Real, taoRieszPerronTerm σ x n y := by
      exact tsum_mul_left
    _ = ((1 / (2 * Real.pi) : Real) : Complex) *
          ∫ y : Real, ∑' n : Nat, taoRieszPerronTerm σ x n y := by
      rw [tsum_integral_taoRieszPerronTerm hσ hx]
    _ = ((1 / (2 * Real.pi) : Real) : Complex) *
        ∫ y : Real,
          taoZetaLogDerivative ((σ : Complex) + (y : Complex) * I) *
            (x : Complex) ^ ((σ : Complex) + (y : Complex) * I) *
            taoRieszMellinKernel ((σ : Complex) + (y : Complex) * I) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      exact tsum_taoRieszPerronTerm_eq hσ hx

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaPoleRemovedGlobal -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Topology


theorem analyticAt_taoZetaPoleRemoved_global (s : Complex) :
    AnalyticAt Complex taoZetaPoleRemoved s := by
  by_cases hs : s = 1
  · subst s
    exact analyticAt_taoZetaPoleRemoved_one
  · have hEq : taoZetaPoleRemoved =ᶠ[nhds s]
        (fun z => (z - 1) * riemannZeta z) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      exact taoZetaPoleRemoved_of_ne_one hz
    have hzeta : AnalyticAt Complex riemannZeta s :=
      analyticOn_riemannZeta s (by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hs)
    exact ((analyticAt_id.sub analyticAt_const).mul hzeta).congr hEq.symm

theorem taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero
    {s : Complex} (hs : s = 1 ∨ riemannZeta s ≠ 0) :
    taoZetaPoleRemoved s ≠ 0 := by
  rcases hs with rfl | hzeta
  · simp
  · by_cases hs1 : s = 1
    · subst s
      simp
    · rw [taoZetaPoleRemoved_of_ne_one hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hzeta

theorem analyticAt_logDeriv_taoZetaPoleRemoved
    {s : Complex} (hH : taoZetaPoleRemoved s ≠ 0) :
    AnalyticAt Complex (logDeriv taoZetaPoleRemoved) s := by
  have hAn := analyticAt_taoZetaPoleRemoved_global s
  unfold logDeriv
  exact hAn.deriv.div hAn hH

theorem taoZetaLogDerivative_eq_inv_sub_logDeriv_poleRemoved_of_ne_zero
    {s : Complex} (hs1 : s ≠ 1) (hzeta : riemannZeta s ≠ 0) :
    taoZetaLogDerivative s = 1 / (s - 1) - logDeriv taoZetaPoleRemoved s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hEq : taoZetaPoleRemoved =ᶠ[nhds s]
      (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
    exact taoZetaPoleRemoved_of_ne_one hz
  have hval := hEq.self_of_nhds
  have hderiv := hEq.deriv_eq
  have hmul := logDeriv_mul s hsub hzeta
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs1)
  have hlinear : logDeriv (fun z : Complex => z - 1) s = 1 / (s - 1) := by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [deriv_sub_const, show deriv (fun z : Complex => z) s = 1 by
      simpa using (deriv_id (x := s))]
  have hmul' : logDeriv (fun z => (z - 1) * riemannZeta z) s =
      1 / (s - 1) + logDeriv riemannZeta s := by
    simpa only [id_eq, hlinear] using! hmul
  have hlogEq : logDeriv taoZetaPoleRemoved s =
      logDeriv (fun z => (z - 1) * riemannZeta z) s := by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [hderiv, hval]
  rw [hlogEq, hmul']
  unfold taoZetaLogDerivative logDeriv
  simp only [Pi.div_apply]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronContourRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


def taoPerronAnalyticFactor (x : Real) (s : Complex) : Complex :=
  (x : Complex) ^ s * taoRieszMellinKernel s

def taoPerronRegularPart (x : Real) (s : Complex) : Complex :=
  -logDeriv taoZetaPoleRemoved s * taoPerronAnalyticFactor x s

def taoPerronFactorDslope (x : Real) (s : Complex) : Complex :=
  dslope (taoPerronAnalyticFactor x) 1 s

def taoPerronHolomorphicRemainder (x : Real) (s : Complex) : Complex :=
  taoPerronFactorDslope x s + taoPerronRegularPart x s

theorem taoPerronAnalyticFactor_one (x : Real) :
    taoPerronAnalyticFactor x 1 = (x : Complex) / 2 := by
  unfold taoPerronAnalyticFactor taoRieszMellinKernel
  norm_num
  ring

theorem differentiableAt_taoPerronAnalyticFactor
    {x : Real} (hx : 0 < x) {s : Complex}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt Complex (taoPerronAnalyticFactor x) s := by
  have hxC : (x : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow : DifferentiableAt Complex (fun z : Complex => (x : Complex) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hxC)
  have hden : DifferentiableAt Complex (fun z : Complex => z * (z + 1)) s := by
    fun_prop
  have hkernel : DifferentiableAt Complex taoRieszMellinKernel s := by
    unfold taoRieszMellinKernel
    have hconst : DifferentiableAt Complex (fun _ : Complex => (1 : Complex)) s := by
      fun_prop
    exact hconst.div hden (mul_ne_zero hs0 hs1)
  exact hpow.mul hkernel

theorem differentiableAt_taoPerronRegularPart
    {x : Real} (hx : 0 < x) {s : Complex}
    (hH : taoZetaPoleRemoved s ≠ 0)
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt Complex (taoPerronRegularPart x) s := by
  unfold taoPerronRegularPart
  exact (analyticAt_logDeriv_taoZetaPoleRemoved hH).differentiableAt.neg.mul
    (differentiableAt_taoPerronAnalyticFactor hx hs0 hs1)

theorem continuousAt_taoPerronFactorDslope
    {x : Real} (hx : 0 < x) {s : Complex}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ContinuousAt (taoPerronFactorDslope x) s := by
  unfold taoPerronFactorDslope
  by_cases hs : s = 1
  · subst s
    exact continuousAt_dslope_same.mpr
      (differentiableAt_taoPerronAnalyticFactor hx one_ne_zero (by norm_num))
  · exact (continuousAt_dslope_of_ne hs).mpr
      (differentiableAt_taoPerronAnalyticFactor hx hs0 hs1).continuousAt

theorem differentiableAt_taoPerronFactorDslope_of_ne_one
    {x : Real} (hx : 0 < x) {s : Complex}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt Complex (taoPerronFactorDslope x) s := by
  unfold taoPerronFactorDslope
  exact (differentiableAt_dslope_of_ne hs).mpr
    (differentiableAt_taoPerronAnalyticFactor hx hs0 hs1)

theorem continuousAt_taoPerronHolomorphicRemainder
    {x : Real} (hx : 0 < x) {s : Complex}
    (hH : taoZetaPoleRemoved s ≠ 0)
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ContinuousAt (taoPerronHolomorphicRemainder x) s := by
  unfold taoPerronHolomorphicRemainder
  exact (continuousAt_taoPerronFactorDslope hx hs0 hs1).add
    (differentiableAt_taoPerronRegularPart hx hH hs0 hs1).continuousAt

theorem differentiableAt_taoPerronHolomorphicRemainder_of_ne_one
    {x : Real} (hx : 0 < x) {s : Complex}
    (hs : s ≠ 1) (hH : taoZetaPoleRemoved s ≠ 0)
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    DifferentiableAt Complex (taoPerronHolomorphicRemainder x) s := by
  unfold taoPerronHolomorphicRemainder
  exact (differentiableAt_taoPerronFactorDslope_of_ne_one hx hs hs0 hs1).add
    (differentiableAt_taoPerronRegularPart hx hH hs0 hs1)

theorem taoPerron_logDerivative_decomposition
    {x : Real} {s : Complex} (hs1 : s ≠ 1)
    (hzeta : riemannZeta s ≠ 0) :
    taoZetaLogDerivative s * taoPerronAnalyticFactor x s =
      (1 / (s - 1)) * taoPerronAnalyticFactor x s +
        taoPerronRegularPart x s := by
  rw [taoZetaLogDerivative_eq_inv_sub_logDeriv_poleRemoved_of_ne_zero hs1 hzeta]
  unfold taoPerronRegularPart
  ring

theorem taoPerron_pole_factor_decomposition
    {x : Real} {s : Complex} (hs : s ≠ 1) :
    (1 / (s - 1)) * taoPerronAnalyticFactor x s =
      ((x : Complex) / 2) / (s - 1) + taoPerronFactorDslope x s := by
  have hds := sub_smul_dslope (taoPerronAnalyticFactor x) 1 s
  change (s - 1) * dslope (taoPerronAnalyticFactor x) 1 s =
    taoPerronAnalyticFactor x s - taoPerronAnalyticFactor x 1 at hds
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [taoPerronAnalyticFactor_one] at hds
  unfold taoPerronFactorDslope
  have hfactor : taoPerronAnalyticFactor x s =
      (x : Complex) / 2 + (s - 1) * dslope (taoPerronAnalyticFactor x) 1 s := by
    calc
      taoPerronAnalyticFactor x s = (x : Complex) / 2 +
          (taoPerronAnalyticFactor x s - (x : Complex) / 2) := by ring
      _ = (x : Complex) / 2 +
          (s - 1) * dslope (taoPerronAnalyticFactor x) 1 s := by rw [hds]
  rw [one_div, hfactor]
  field_simp [hden]

theorem taoPerron_full_integrand_decomposition
    {x : Real} {s : Complex} (hs : s ≠ 1)
    (hzeta : riemannZeta s ≠ 0) :
    taoZetaLogDerivative s * taoPerronAnalyticFactor x s =
      ((x : Complex) / 2) / (s - 1) +
        taoPerronHolomorphicRemainder x s := by
  rw [taoPerron_logDerivative_decomposition hs hzeta,
    taoPerron_pole_factor_decomposition hs]
  unfold taoPerronHolomorphicRemainder
  ring

theorem differentiableOn_taoPerronRegularPart_rectangle
    {β σ T x : Real} (hβ : 0 < β) (hx : 0 < x)
    (hzero : ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
      s = 1 ∨ riemannZeta s ≠ 0) :
    DifferentiableOn Complex (taoPerronRegularPart x)
      (Set.Icc β σ ×ℂ Set.Icc (-T) T) := by
  intro s hs
  have hrect := hs
  rw [Complex.mem_reProdIm] at hrect
  have hs0 : s ≠ 0 := by
    intro hs
    subst s
    norm_num at hrect
    linarith
  have hsplus : s + 1 ≠ 0 := by
    intro hs
    have hre := congrArg Complex.re hs
    simp at hre
    linarith [hrect.1.1]
  have hH : taoZetaPoleRemoved s ≠ 0 :=
    taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero (hzero s hs)
  exact (differentiableAt_taoPerronRegularPart hx hH hs0 hsplus).differentiableWithinAt

theorem taoPerronRegularPart_rectangle_boundary_eq_zero
    {β σ T x : Real} (hβ : 0 < β) (hβσ : β ≤ σ)
    (hT : 0 ≤ T) (hx : 0 < x)
    (hzero : ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
      s = 1 ∨ riemannZeta s ≠ 0) :
    (∫ u : Real in β..σ,
        taoPerronRegularPart x ((u : Complex) + ((-T : Real) : Complex) * I)) -
      (∫ u : Real in β..σ,
        taoPerronRegularPart x ((u : Complex) + (T : Complex) * I)) +
      I * (∫ v : Real in (-T)..T,
        taoPerronRegularPart x ((σ : Complex) + (v : Complex) * I)) -
      I * (∫ v : Real in (-T)..T,
        taoPerronRegularPart x ((β : Complex) + (v : Complex) * I)) = 0 := by
  let z : Complex := (β : Complex) + ((-T : Real) : Complex) * I
  let w : Complex := (σ : Complex) + (T : Complex) * I
  have hzre : z.re = β := by simp [z]
  have hwre : w.re = σ := by simp [w]
  have hzim : z.im = -T := by simp [z]
  have hwim : w.im = T := by simp [w]
  have hdiff : DifferentiableOn Complex (taoPerronRegularPart x)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le hβσ,
      Set.uIcc_of_le (neg_le_self hT)]
    exact differentiableOn_taoPerronRegularPart_rectangle hβ hx hzero
  have hboundary := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (taoPerronRegularPart x) z w hdiff
  simpa only [hzre, hwre, hzim, hwim, Complex.real_smul] using! hboundary

theorem continuousOn_taoPerronHolomorphicRemainder_rectangle
    {β σ T x : Real} (hβ : 0 < β) (hx : 0 < x)
    (hzero : ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
      s = 1 ∨ riemannZeta s ≠ 0) :
    ContinuousOn (taoPerronHolomorphicRemainder x)
      (Set.Icc β σ ×ℂ Set.Icc (-T) T) := by
  intro s hs
  have hrect := hs
  rw [Complex.mem_reProdIm] at hrect
  have hs0 : s ≠ 0 := by
    intro hs
    subst s
    norm_num at hrect
    linarith
  have hsplus : s + 1 ≠ 0 := by
    intro hs
    have hre := congrArg Complex.re hs
    simp at hre
    linarith [hrect.1.1]
  have hH : taoZetaPoleRemoved s ≠ 0 :=
    taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero (hzero s hs)
  exact (continuousAt_taoPerronHolomorphicRemainder hx hH hs0 hsplus).continuousWithinAt

theorem taoPerronHolomorphicRemainder_rectangle_boundary_eq_zero
    {β σ T x : Real} (hβ : 0 < β) (hβσ : β ≤ σ)
    (hT : 0 ≤ T) (hx : 0 < x)
    (hzero : ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
      s = 1 ∨ riemannZeta s ≠ 0) :
    (∫ u : Real in β..σ,
        taoPerronHolomorphicRemainder x
          ((u : Complex) + ((-T : Real) : Complex) * I)) -
      (∫ u : Real in β..σ,
        taoPerronHolomorphicRemainder x
          ((u : Complex) + (T : Complex) * I)) +
      I * (∫ v : Real in (-T)..T,
        taoPerronHolomorphicRemainder x
          ((σ : Complex) + (v : Complex) * I)) -
      I * (∫ v : Real in (-T)..T,
        taoPerronHolomorphicRemainder x
          ((β : Complex) + (v : Complex) * I)) = 0 := by
  let z : Complex := (β : Complex) + ((-T : Real) : Complex) * I
  let w : Complex := (σ : Complex) + (T : Complex) * I
  have hzre : z.re = β := by simp [z]
  have hwre : w.re = σ := by simp [w]
  have hzim : z.im = -T := by simp [z]
  have hwim : w.im = T := by simp [w]
  have hcont : ContinuousOn (taoPerronHolomorphicRemainder x)
      (Set.Icc β σ ×ℂ Set.Icc (-T) T) :=
    continuousOn_taoPerronHolomorphicRemainder_rectangle hβ hx hzero
  have hcont' : ContinuousOn (taoPerronHolomorphicRemainder x)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le hβσ,
      Set.uIcc_of_le (neg_le_self hT)]
    exact hcont
  have hdiff : ∀ s ∈ (Set.Ioo β σ ×ℂ Set.Ioo (-T) T) \ ({1} : Set Complex),
      DifferentiableAt Complex (taoPerronHolomorphicRemainder x) s := by
    intro s hs
    have hopen := hs.1
    rw [Complex.mem_reProdIm] at hopen
    have hclosed : s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hopen.1.1.le, hopen.1.2.le⟩,
        ⟨hopen.2.1.le, hopen.2.2.le⟩⟩
    have hsne : s ≠ 1 := by
      simpa only [Set.mem_singleton_iff] using hs.2
    have hs0 : s ≠ 0 := by
      intro hs0
      subst s
      norm_num at hopen
      linarith
    have hsplus : s + 1 ≠ 0 := by
      intro hsplus
      have hre := congrArg Complex.re hsplus
      simp at hre
      linarith [hopen.1.1]
    have hH : taoZetaPoleRemoved s ≠ 0 :=
      taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero (hzero s hclosed)
    exact differentiableAt_taoPerronHolomorphicRemainder_of_ne_one
      hx hsne hH hs0 hsplus
  have hboundary :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (taoPerronHolomorphicRemainder x) z w ({1} : Set Complex)
      (Set.countable_singleton 1) hcont' (by
        simpa only [hzre, hwre, hzim, hwim, min_eq_left hβσ,
          max_eq_right hβσ, min_eq_left (neg_le_self hT),
          max_eq_right (neg_le_self hT)] using hdiff)
  simpa only [hzre, hwre, hzim, hwim, Complex.real_smul] using! hboundary

theorem exists_taoZeta_zero_free_closed_rectangles :
    ∃ c : Real, 0 < c ∧
      ∀ H β σ T : Real,
        0 ≤ H → 0 ≤ T → T ≤ H →
        1 - c / Real.log (3 + H) < β →
        β ≤ σ →
        ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
          riemannZeta s ≠ 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_riemannZeta_zero_free_rectangles
  refine ⟨c, hc, ?_⟩
  intro H β σ T hH hT hTH hβ hβσ s hs
  have hrect := hs
  rw [Complex.mem_reProdIm] at hrect
  have himT : |s.im| ≤ T := abs_le.mpr hrect.2
  have himH : |s.im| ≤ H := himT.trans hTH
  have hre : 1 - c / Real.log (3 + H) < s.re := hβ.trans_le hrect.1.1
  have hz := hzero H s.im s.re hH himH hre
  simpa only [Complex.re_add_im] using hz

theorem exists_taoPerronRegularPart_zero_free_rectangle_boundary :
    ∃ c : Real, 0 < c ∧
      ∀ H β σ T x : Real,
        0 ≤ H → 0 ≤ T → T ≤ H →
        0 < β → β ≤ σ → 0 < x →
        1 - c / Real.log (3 + H) < β →
        (∫ u : Real in β..σ,
            taoPerronRegularPart x ((u : Complex) + ((-T : Real) : Complex) * I)) -
          (∫ u : Real in β..σ,
            taoPerronRegularPart x ((u : Complex) + (T : Complex) * I)) +
          I * (∫ v : Real in (-T)..T,
            taoPerronRegularPart x ((σ : Complex) + (v : Complex) * I)) -
          I * (∫ v : Real in (-T)..T,
            taoPerronRegularPart x ((β : Complex) + (v : Complex) * I)) = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_taoZeta_zero_free_closed_rectangles
  refine ⟨c, hc, ?_⟩
  intro H β σ T x hH hT hTH hβ hβσ hx hstrip
  apply taoPerronRegularPart_rectangle_boundary_eq_zero hβ hβσ hT hx
  intro s hs
  exact Or.inr (hzero H β σ T hH hT hTH hstrip hβσ s hs)

end

end Erdos1212Kernel
end
