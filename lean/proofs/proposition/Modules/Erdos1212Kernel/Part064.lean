import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part010
import Erdos1212Kernel.Part025
import Erdos1212Kernel.Part026
import Erdos1212Kernel.Part028
import Erdos1212Kernel.Part029
import Erdos1212Kernel.Part041
import Erdos1212Kernel.Part045
import Erdos1212Kernel.Part051
import Erdos1212Kernel.Part063
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded

/- Erdos1212Kernel.DeBruijnNormalizedComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

/-- The formerly unknown Volterra comparison fixedValue is now identified
from both actual conserved pairings. No normalization hypothesis remains. -/
theorem deBruijnF1_rho_normalization :
    Tendsto (fun u : Real => deBruijnF1 u / deBruijnRho u) atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) ∧
    Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨C, hC, hRatio, hInv⟩ := deBruijnF1_rho_positive_comparison
  have hEq := deBruijnComparisonConstant_eq hC hInv
  subst C
  refine ⟨hRatio, ?_⟩
  simpa only [Real.exp_neg, one_div, inv_inv] using hInv

def deBruijnRhoSaddleMain (u : Real) : Real := Real.exp Real.eulerMascheroniConstant * deBruijnF1SaddleMain u

theorem deBruijnRhoSaddleMain_pos (u : Real) : 0 < deBruijnRhoSaddleMain u :=
  mul_pos (Real.exp_pos _) (deBruijnF1SaddleMain_pos u)

theorem tendsto_deBruijnRho_saddle_ratio :
    Tendsto (fun u : Real => deBruijnRho u / deBruijnRhoSaddleMain u) atTop (nhds 1) := by
  have h := (deBruijnF1_rho_normalization.2.mul tendsto_deBruijnF1_saddle_ratio).div_const (Real.exp Real.eulerMascheroniConstant)
  simp only [mul_one, div_self (Real.exp_pos Real.eulerMascheroniConstant).ne'] at h
  apply h.congr'
  filter_upwards [eventually_deBruijnF1_pos] with u hu
  unfold deBruijnRhoSaddleMain
  field_simp [hu.ne', (Real.exp_pos Real.eulerMascheroniConstant).ne', (deBruijnF1SaddleMain_pos u).ne']

theorem deBruijnRho_saddle_asymptotic : Asymptotics.IsEquivalent atTop deBruijnRho deBruijnRhoSaddleMain :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_deBruijnRho_saddle_ratio

/-- Transport back to the actual positive-axis Dickman function used by
the downstream sieve development, rather than changing its carrier. -/
theorem iwaniecDickman_saddle_asymptotic : Asymptotics.IsEquivalent atTop iwaniecDickman deBruijnRhoSaddleMain := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_deBruijnRho_saddle_ratio.congr'
  filter_upwards [eventually_ge_atTop (0 : Real)] with u hu
  rw [deBruijnRho_eq_dickman hu]
  rfl

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnRhoSaddleNormalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnRho1951Main (u : Real) : Real :=
  Real.exp Real.eulerMascheroniConstant / Real.sqrt (2 * Real.pi * u) *
    Real.exp (-deBruijn1951SaddleIntegral (deBruijnSaddle u))

theorem deBruijnRho1951Main_pos {u : Real} (hu : 1 < u) : 0 < deBruijnRho1951Main u := by
  have hu0 : 0 < u := by linarith
  unfold deBruijnRho1951Main
  positivity

theorem deBruijnF1GaussianCoefficient_reciprocal :
    deBruijnF1GaussianCoefficient = 1 / Real.sqrt (2 * Real.pi) := by
  have hs := Real.sqrt_pos.mpr (show 0 < 2 * Real.pi by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  unfold deBruijnF1GaussianCoefficient
  apply (div_eq_div_iff (show 2 * Real.pi ≠ 0 by positivity) hs.ne').mpr
  nlinarith

theorem deBruijnRhoSaddleMain_eq (u : Real) :
    deBruijnRhoSaddleMain u = Real.exp Real.eulerMascheroniConstant * deBruijnSaddleHeight u /
      (Real.sqrt (2 * Real.pi) * Real.sqrt (deBruijnSaddleCurvature u)) := by
  rw [deBruijnRhoSaddleMain, deBruijnF1SaddleMain_eq, deBruijnF1GaussianCoefficient_reciprocal]
  ring

theorem deBruijnRho1951Main_eq {u : Real} (hu : 1 < u) :
    deBruijnRho1951Main u = Real.exp Real.eulerMascheroniConstant * deBruijnSaddleHeight u /
      (Real.sqrt (2 * Real.pi) * Real.sqrt u) := by
  unfold deBruijnRho1951Main
  rw [deBruijn1951SaddleIntegral_height hu, Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity)]
  ring

theorem deBruijnRho1951Main_ratio {u : Real} (hu : 1 < u) :
    deBruijnRhoSaddleMain u / deBruijnRho1951Main u = Real.sqrt (u / deBruijnSaddleCurvature u) := by
  have hu0 : 0 < u := by linarith
  have hp := Real.sqrt_pos.mpr (show 0 < 2 * Real.pi by positivity)
  have hs := Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u)
  have huS := Real.sqrt_pos.mpr hu0
  rw [deBruijnRhoSaddleMain_eq, deBruijnRho1951Main_eq hu, Real.sqrt_div hu0.le]
  field_simp [(Real.exp_pos Real.eulerMascheroniConstant).ne', (deBruijnSaddleHeight_pos u).ne', hp.ne', hs.ne', huS.ne']

theorem tendsto_deBruijnRho1951Main_ratio :
    Tendsto (fun u : Real => deBruijnRhoSaddleMain u / deBruijnRho1951Main u) atTop (nhds 1) := by
  have h := (Real.continuous_sqrt.tendsto (1 : Real)).comp tendsto_deBruijnSaddleCurvature_inverse_ratio
  rw [Real.sqrt_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact (deBruijnRho1951Main_ratio hu).symm

theorem tendsto_deBruijnRho1951_ratio :
    Tendsto (fun u : Real => deBruijnRho u / deBruijnRho1951Main u) atTop (nhds 1) := by
  have h := tendsto_deBruijnRho_saddle_ratio.mul tendsto_deBruijnRho1951Main_ratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  field_simp [(deBruijnRhoSaddleMain_pos u).ne', (deBruijnRho1951Main_pos hu).ne']

/-- The literal displayed formula (1.6), with its exact exponent integral
and numerical prefactor, obtained through the original Section 2 route. -/
theorem deBruijn1951_rho_asymptotic_formula :
    Tendsto (fun u : Real => deBruijnRho u /
      (Real.exp Real.eulerMascheroniConstant / Real.sqrt (2 * Real.pi * u) *
        Real.exp (-(∫ s in (0 : Real)..(deBruijnSaddle u), (s * Real.exp s - Real.exp s + 1) / s))))
      atTop (nhds 1) := tendsto_deBruijnRho1951_ratio

theorem deBruijn1951_rho_asymptotic : Asymptotics.IsEquivalent atTop deBruijnRho deBruijnRho1951Main :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_deBruijnRho1951_ratio

theorem iwaniecDickman_1951_asymptotic : Asymptotics.IsEquivalent atTop iwaniecDickman deBruijnRho1951Main := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_deBruijnRho1951_ratio.congr'
  filter_upwards [eventually_ge_atTop (0 : Real)] with u hu
  rw [deBruijnRho_eq_dickman hu]
  rfl

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnRhoLogSaddle -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnRho1951Main_log {u : Real} (hu : 1 < u) :
    Real.log (deBruijnRho1951Main u) = Real.eulerMascheroniConstant -
      (Real.log (2 * Real.pi) + Real.log u) / 2 - deBruijn1951SaddleIntegral (deBruijnSaddle u) := by
  have hu0 : 0 < u := by linarith
  have hp : 0 < 2 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (2 * Real.pi * u) := by positivity
  unfold deBruijnRho1951Main
  rw [Real.log_mul (div_ne_zero (Real.exp_pos _).ne' hs.ne') (Real.exp_pos _).ne',
    Real.log_div (Real.exp_pos _).ne' hs.ne', Real.log_exp, Real.log_exp,
    Real.log_sqrt (by positivity), Real.log_mul hp.ne' hu0.ne']
  ring

theorem deBruijnRho_log_saddle_identity {u : Real} (hu : 1 < u) :
    Real.log (deBruijnRho u) + deBruijn1951SaddleIntegral (deBruijnSaddle u) =
      Real.eulerMascheroniConstant - (Real.log (2 * Real.pi) + Real.log u) / 2 +
        Real.log (deBruijnRho u / deBruijnRho1951Main u) := by
  have hρ : 0 < deBruijnRho u := by
    rw [deBruijnRho_eq_dickman (by linarith : 0 ≤ u)]
    exact iwaniecDickman_pos (by linarith)
  rw [Real.log_div hρ.ne' (deBruijnRho1951Main_pos hu).ne', deBruijnRho1951Main_log hu]
  ring

theorem tendsto_deBruijnRho_log_saddle_ratio :
    Tendsto (fun u : Real => Real.log (deBruijnRho u / deBruijnRho1951Main u)) atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : Real) ≠ 0)).tendsto.comp tendsto_deBruijnRho1951_ratio
  simpa only [Real.log_one] using! h

theorem deBruijnRho_log_saddle_bound {u : Real} (hu : 1 < u)
    (hr : |Real.log (deBruijnRho u / deBruijnRho1951Main u)| ≤ 1) :
    |Real.log (deBruijnRho u) + deBruijn1951SaddleIntegral (deBruijnSaddle u)| ≤
      |Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1 + Real.log u := by
  have hL := Real.log_pos hu
  have hnum : |(Real.log (2 * Real.pi) + Real.log u) / 2| ≤ |Real.log (2 * Real.pi)| + Real.log u := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
    calc
      _ ≤ |Real.log (2 * Real.pi) + Real.log u| := div_le_self (abs_nonneg _) (by norm_num)
      _ ≤ _ := by simpa only [abs_of_pos hL] using abs_add_le (Real.log (2 * Real.pi)) (Real.log u)
  have hpre := abs_add_le Real.eulerMascheroniConstant (-((Real.log (2 * Real.pi) + Real.log u) / 2))
  rw [abs_neg, ← sub_eq_add_neg] at hpre
  have hsum := abs_add_le (Real.eulerMascheroniConstant - (Real.log (2 * Real.pi) + Real.log u) / 2)
    (Real.log (deBruijnRho u / deBruijnRho1951Main u))
  rw [deBruijnRho_log_saddle_identity hu]
  linarith

theorem deBruijnRho_log_saddle_error :
    Asymptotics.IsBigO atTop (fun u : Real => Real.log (deBruijnRho u) + deBruijn1951SaddleIntegral (deBruijnSaddle u))
      deBruijnRhoLogErrorScale := by
  have hnorm : Tendsto (fun u : Real => |Real.log (deBruijnRho u / deBruijnRho1951Main u)|) atTop (nhds 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using tendsto_deBruijnRho_log_saddle_ratio.norm
  have hr := hnorm.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))
  let D := |Real.eulerMascheroniConstant| + |Real.log (2 * Real.pi)| + 1
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_gt_atTop (1 : Real), hr, eventually_deBruijnRhoLogErrorScale_ge_log,
    tendsto_deBruijnRhoLogErrorScale.eventually_ge_atTop D,
    tendsto_deBruijnRhoLogErrorScale.eventually_ge_atTop 0] with u hu hratio hL hD hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  have h := deBruijnRho_log_saddle_bound hu hratio.le
  dsimp [D] at hD
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnRhoLogExpansion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnRho_log_expansion :
    Asymptotics.IsBigO atTop (fun u : Real => Real.log (deBruijnRho u) + deBruijnRhoLogMain u) deBruijnRhoLogErrorScale := by
  have h := deBruijnRho_log_saddle_error.sub deBruijn1951SaddleIntegral_log_expansion
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards with u
  ring

def deBruijnRhoLogRemainder (u : Real) : Real :=
  -(Real.log (deBruijnRho u) + deBruijnRhoLogMain u) / u

theorem deBruijnRhoLogRemainder_bound :
    Asymptotics.IsBigO atTop deBruijnRhoLogRemainder deBruijnSaddleLogErrorScale := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp deBruijnRho_log_expansion
  apply Asymptotics.IsBigO.of_bound c
  filter_upwards [hc, eventually_gt_atTop (0 : Real)] with u hu hu0
  have h : |Real.log (deBruijnRho u) + deBruijnRhoLogMain u| ≤ c * (u * |deBruijnSaddleLogErrorScale u|) := by
    simpa only [Real.norm_eq_abs, deBruijnRhoLogErrorScale, deBruijnSaddleLogErrorScale, abs_mul, abs_of_pos hu0] using hu
  change |-(Real.log (deBruijnRho u) + deBruijnRhoLogMain u) / u| ≤ c * |deBruijnSaddleLogErrorScale u|
  rw [abs_div, abs_neg, abs_of_pos hu0]
  apply (div_le_iff₀ hu0).mpr
  calc
    _ ≤ c * (u * |deBruijnSaddleLogErrorScale u|) := h
    _ = _ := by ring

theorem deBruijnRho_logarithmic_identity {u : Real} (hu : 1 < u) :
    deBruijnRho u = Real.exp (-u * (Real.log u + Real.log (Real.log u) - 1 - 1 / Real.log u +
      Real.log (Real.log u) / Real.log u + deBruijnRhoLogRemainder u)) := by
  have hu0 : 0 < u := by linarith
  have hρ : 0 < deBruijnRho u := by
    rw [deBruijnRho_eq_dickman hu0.le]
    exact iwaniecDickman_pos hu0.le
  have he : -u * (Real.log u + Real.log (Real.log u) - 1 - 1 / Real.log u +
      Real.log (Real.log u) / Real.log u + deBruijnRhoLogRemainder u) = Real.log (deBruijnRho u) := by
    unfold deBruijnRhoLogRemainder deBruijnRhoLogMain
    field_simp [hu0.ne']
    <;> ring
  rw [he, Real.exp_log hρ]

/-- Literal de Bruijn 1951 (1.8): all displayed signs and coefficients
and the stated big-O remainder inside the exponent are retained. -/
theorem deBruijn1951_rho_logarithmic_formula :
    ∃ E : Real → Real,
      Asymptotics.IsBigO atTop E (fun u => (Real.log (Real.log u)) ^ 2 / (Real.log u) ^ 2) ∧
      ∀ᶠ u : Real in atTop, deBruijnRho u = Real.exp (-u *
        (Real.log u + Real.log (Real.log u) - 1 - 1 / Real.log u + Real.log (Real.log u) / Real.log u + E u)) := by
  refine ⟨deBruijnRhoLogRemainder, deBruijnRhoLogRemainder_bound, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact deBruijnRho_logarithmic_identity hu

theorem iwaniecDickman_logarithmic_formula :
    ∃ E : Real → Real,
      Asymptotics.IsBigO atTop E (fun u => (Real.log (Real.log u)) ^ 2 / (Real.log u) ^ 2) ∧
      ∀ᶠ u : Real in atTop, iwaniecDickman u = Real.exp (-u *
        (Real.log u + Real.log (Real.log u) - 1 - 1 / Real.log u + Real.log (Real.log u) / Real.log u + E u)) := by
  obtain ⟨E, hE, hEq⟩ := deBruijn1951_rho_logarithmic_formula
  refine ⟨E, hE, ?_⟩
  filter_upwards [hEq, eventually_ge_atTop (0 : Real)] with u hu hpos
  rw [deBruijnRho_eq_dickman hpos] at hu
  exact hu

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecDickmanSharpExponent -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem tendsto_deBruijnSaddleLogErrorScale : Tendsto deBruijnSaddleLogErrorScale atTop (nhds 0) := by
  have h := iwaniec_tendsto_loglog_div_log.pow 2
  simpa only [zero_pow (by decide : (2 : Nat) ≠ 0), div_pow, deBruijnSaddleLogErrorScale] using! h

theorem tendsto_deBruijnRhoLogRemainder : Tendsto deBruijnRhoLogRemainder atTop (nhds 0) :=
  deBruijnRhoLogRemainder_bound.trans_tendsto tendsto_deBruijnSaddleLogErrorScale

def iwaniecDickmanSharpCorrection (s : Real) : Real :=
  (Real.log (iwaniecDickman s) + iwaniecAuxSharpExponent s) / s

theorem iwaniecDickmanSharpCorrection_eq {s : Real} (hs : 1 < s) :
    iwaniecDickmanSharpCorrection s = 1 + 1 / Real.log s - Real.log (Real.log s) / Real.log s - deBruijnRhoLogRemainder s := by
  have hs0 : 0 < s := by linarith
  have h := congrArg Real.log (deBruijnRho_logarithmic_identity hs)
  rw [deBruijnRho_eq_dickman hs0.le, Real.log_exp] at h
  unfold iwaniecDickmanSharpCorrection iwaniecAuxSharpExponent
  rw [h]
  field_simp [hs0.ne']
  <;> ring

theorem tendsto_iwaniecDickmanSharpCorrection : Tendsto iwaniecDickmanSharpCorrection atTop (nhds 1) := by
  have h := (((tendsto_const_nhds (x := (1 : Real))).add iwaniec_tendsto_log_inverse).sub
    iwaniec_tendsto_loglog_div_log).sub tendsto_deBruijnRhoLogRemainder
  simp only [add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with s hs
  exact (iwaniecDickmanSharpCorrection_eq hs).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSharpShiftLimits -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniec_tendsto_sub_two : Tendsto (fun s : Real => s - 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b + 2)] with s hs
  linarith

theorem iwaniec_tendsto_shift_ratio : Tendsto (fun s : Real => (s - 2) / s) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : Real))).sub
    ((tendsto_const_nhds (x := (2 : Real))).div_atTop tendsto_id)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
  change 1 - 2 / s = (s - 2) / s
  field_simp

theorem iwaniec_tendsto_inverse_shift_ratio : Tendsto (fun s : Real => s / (s - 2)) atTop (nhds 1) := by
  simpa only [inv_div, inv_one] using iwaniec_tendsto_shift_ratio.inv₀ (by norm_num : (1 : Real) ≠ 0)

theorem iwaniec_tendsto_log_shift_difference :
    Tendsto (fun s : Real => Real.log s - Real.log (s - 2)) atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : Real) ≠ 0)).tendsto.comp iwaniec_tendsto_inverse_shift_ratio
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (3 : Real)] with s hs
  exact Real.log_div (by linarith : s ≠ 0) (by linarith : s - 2 ≠ 0)

theorem iwaniec_tendsto_log_shift_ratio :
    Tendsto (fun s : Real => Real.log s / Real.log (s - 2)) atTop (nhds 1) := by
  have hlag : Tendsto (fun s : Real => Real.log (s - 2)) atTop atTop := Real.tendsto_log_atTop.comp iwaniec_tendsto_sub_two
  have h := (tendsto_const_nhds (x := (1 : Real))).add (iwaniec_tendsto_log_shift_difference.div_atTop hlag)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (3 : Real)] with s hs
  have hL := Real.log_pos (show 1 < s - 2 by linarith)
  field_simp [hL.ne']
  <;> ring

theorem iwaniec_tendsto_loglog_shift_difference :
    Tendsto (fun s : Real => Real.log (Real.log s) - Real.log (Real.log (s - 2))) atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : Real) ≠ 0)).tendsto.comp iwaniec_tendsto_log_shift_ratio
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (3 : Real)] with s hs
  exact Real.log_div (Real.log_pos (show 1 < s by linarith)).ne' (Real.log_pos (show 1 < s - 2 by linarith)).ne'

/-- The literal s-2 shift in the source upper bound costs o(s) in the
main exponent. Its two logarithmic components are both retained. -/
theorem iwaniecAuxSharpExponent_shift_difference :
    Tendsto (fun s : Real => (iwaniecAuxSharpExponent s - iwaniecAuxSharpExponent (s - 2)) / s) atTop (nhds 0) := by
  have hlog : Tendsto (fun s : Real => Real.log s / s) atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_deBruijn_log_power_div 1
  have h := ((hlog.add iwaniec_tendsto_loglog_div_self).const_mul 2).add
    (iwaniec_tendsto_shift_ratio.mul (iwaniec_tendsto_log_shift_difference.add iwaniec_tendsto_loglog_shift_difference))
  simp only [zero_add, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
  unfold iwaniecAuxSharpExponent
  field_simp
  <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryDickmanWindows -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The lower unweighted average in the source's Lemma 9. -/
theorem iwaniecAuxM_gt_dickman_average {s : Real} (hs : 3 ≤ s) :
    (1 / s) * (∫ x in (s - 1)..s, iwaniecAuxM x) < iwaniecAuxM s := by
  have h := iwaniecAuxM_unweighted_window_lt hs
  have hM := iwaniecAuxM_pos (s := s) (by linarith)
  have hstrong : (∫ x in (s - 1)..s, iwaniecAuxM x) < s * iwaniecAuxM s := by nlinarith
  rw [one_div_mul_eq_div, div_lt_iff₀ (show 0 < s by linarith)]
  nlinarith

/-- The upper unweighted average in the same source proof, with its
different denominator `s-2` retained exactly. -/
theorem iwaniecAuxM_lt_shifted_dickman_average {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxM s < (1 / (s - 2)) * (∫ x in (s - 1)..s, iwaniecAuxM x) := by
  have hintW := iwaniecIntervalIntegrable_of_continuousOn_one _
    iwaniecAuxMWindowKernel_continuousOn (a := s - 1) (b := s) (by linarith) (by linarith)
  have hintM := iwaniecIntervalIntegrable_of_continuousOn_one _
    (iwaniecAuxFunction_continuousOn (-1)) (a := s - 1) (b := s) (by linarith) (by linarith)
  have hpoint : ∀ x ∈ Set.Icc (s - 1) s, iwaniecAuxMWindowKernel x ≤ iwaniecAuxM x := by
    intro x hx
    have hxTwo : 2 ≤ x := by linarith [hx.1]
    have hw : iwaniecAuxMWindowWeight x ≤ 1 := by
      unfold iwaniecAuxMWindowWeight
      have hnn : 0 ≤ (1 : Real) / (2 * x ^ 2) := by positivity
      linarith
    exact mul_le_of_le_one_left (iwaniecAuxM_pos hxTwo).le hw
  have hi := intervalIntegral.integral_mono_on (show s - 1 ≤ s by linarith) hintW hintM hpoint
  have hw := iwaniecAuxM_window_identity hs
  change iwaniecAuxMCoefficient s * iwaniecAuxM s =
    ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x at hw
  rw [← hw] at hi
  change iwaniecAuxMCoefficient s * iwaniecAuxM s ≤ ∫ x in (s - 1)..s, iwaniecAuxM x at hi
  have hcoef : s - 2 < iwaniecAuxMCoefficient s := by
    unfold iwaniecAuxMCoefficient
    rw [lt_div_iff₀ (show 0 < s by linarith)]
    nlinarith
  have hprod := mul_lt_mul_of_pos_right hcoef (iwaniecAuxM_pos (s := s) (by linarith))
  rw [one_div_mul_eq_div, lt_div_iff₀ (show 0 < s - 2 by linarith)]
  nlinarith

theorem iwaniecAuxM_add_two_lt_dickman_average {s : Real} (hs : 1 ≤ s) :
    iwaniecAuxM (s + 2) < (1 / s) * (∫ x in (s - 1)..s, iwaniecAuxM (x + 2)) := by
  have h := iwaniecAuxM_lt_shifted_dickman_average (s := s + 2) (by linarith)
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [show s + (2 : Real) - 2 = s by ring,
    show s - (1 : Real) + 2 = s + 2 - 1 by ring] using h

theorem iwaniecAuxM_initial_ge_three_halves {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    (3 / 2 : Real) ≤ iwaniecAuxM s := by
  have hu : 0 < s - 1 := by linarith [hs.1]
  have hinv : (1 / 2 : Real) ≤ 1 / (s - 1) := by
    rw [le_div_iff₀ hu]
    linarith [hs.2]
  have hlog := Real.log_le_sub_one_of_pos hu
  rw [iwaniecAuxM_initial hs.2]
  linarith [hs.2]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryDickmanComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The source's lower comparison with rho, now for the actual
constructed functions rather than an assumed comparison principle. -/
theorem iwaniecDickman_lt_auxM {s : Real} (hs : 2 ≤ s) :
    iwaniecDickman s < iwaniecAuxM s := by
  have hinit : ∀ x ∈ Set.Icc (2 : Real) 3, iwaniecDickman x < iwaniecAuxM x := by
    intro x hx
    have hr := iwaniecDickman_le_one (s := x) (by linarith [hx.1])
    have hm := iwaniecAuxM_initial_ge_three_halves hx
    linarith
  by_contra hnot
  have hsBad : iwaniecAuxM s ≤ iwaniecDickman s := le_of_not_gt hnot
  have hsHigh : 3 < s := by
    by_contra hnotHigh
    have h := hinit s ⟨hs, le_of_not_gt hnotHigh⟩
    linarith
  let gap := fun x : Real => iwaniecAuxM x - iwaniecDickman x
  let bad : Set Real := Set.Icc 3 s ∩ gap ⁻¹' Set.Iic 0
  have hc : ContinuousOn gap (Set.Icc (3 : Real) s) := by
    apply (iwaniecAuxM_continuousOn.sub iwaniecDickman_continuous.continuousOn).mono
    intro x hx
    change (2 : Real) ≤ x
    linarith [hx.1]
  have hclosed : IsClosed bad := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast (show bad.Nonempty from
    ⟨s, ⟨⟨hsHigh.le, le_rfl⟩, sub_nonpos.mpr hsBad⟩⟩)
  have haThree : 3 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have haBad : iwaniecAuxM a ≤ iwaniecDickman a := sub_nonpos.mp ha.1.2
  have hbefore : ∀ x : Real, 2 ≤ x → x < a → iwaniecDickman x ≤ iwaniecAuxM x := by
    intro x hx hxa
    by_cases hxThree : x ≤ 3
    · exact (hinit x ⟨hx, hxThree⟩).le
    · by_contra hnotx
      have hxBad : x ∈ bad := ⟨⟨(lt_of_not_ge hxThree).le, hxa.le.trans haUpper⟩,
        sub_nonpos.mpr (lt_of_not_ge hnotx).le⟩
      have hax := ha.2 hxBad
      linarith
  have hintM : IntervalIntegrable iwaniecAuxM volume (a - 1) a :=
    iwaniecIntervalIntegrable_of_continuousOn_one _ (iwaniecAuxFunction_continuousOn (-1)) (by linarith) (by linarith)
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo (show a - 1 ≤ a by linarith)
    (iwaniecDickman_continuous.intervalIntegrable (a - 1) a) hintM
    (fun x hx => hbefore x (by linarith [hx.1]) hx.2)
  have hm := iwaniecAuxM_gt_dickman_average haThree
  rw [one_div_mul_eq_div, div_lt_iff₀ (show 0 < a by linarith)] at hm
  have hr := iwaniecDickman_window_identity (s := a) (by linarith)
  have hcMul := mul_le_mul_of_nonneg_left haBad (show 0 ≤ a by linarith)
  nlinarith

/-- The upper comparison uses the source's exact `s+2` shift. -/
theorem iwaniecAuxM_add_two_lt_three_dickman {s : Real} (hs : 1 ≤ s) :
    iwaniecAuxM (s + 2) < 3 * iwaniecDickman s := by
  let f := fun x : Real => iwaniecAuxM (x + 2)
  have hcF : ContinuousOn f (Set.Ici (0 : Real)) := by
    apply iwaniecAuxM_continuousOn.comp (continuousOn_id.add continuousOn_const)
    intro x hx
    change (2 : Real) ≤ x + 2
    linarith [hx.out]
  have hinit : ∀ x ∈ Set.Icc (0 : Real) 1, f x ≤ 3 * iwaniecDickman x := by
    intro x hx
    rw [iwaniecDickman_initial hx.2, mul_one]
    exact iwaniecAuxM_le_three (by linarith [hx.1])
  by_contra hnot
  have hsBad : 3 * iwaniecDickman s ≤ f s := le_of_not_gt hnot
  let gap := fun x => f x - 3 * iwaniecDickman x
  let bad : Set Real := Set.Icc 1 s ∩ gap ⁻¹' Set.Ici 0
  have hc : ContinuousOn gap (Set.Icc (1 : Real) s) := by
    apply (hcF.sub (continuousOn_const.mul iwaniecDickman_continuous.continuousOn)).mono
    intro x hx
    change (0 : Real) ≤ x
    linarith [hx.1]
  have hclosed : IsClosed bad := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast (show bad.Nonempty from
    ⟨s, ⟨⟨hs, le_rfl⟩, sub_nonneg.mpr hsBad⟩⟩)
  have haOne : 1 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have haBad : 3 * iwaniecDickman a ≤ f a := sub_nonneg.mp ha.1.2
  have hbefore : ∀ x : Real, 0 ≤ x → x < a → f x ≤ 3 * iwaniecDickman x := by
    intro x hx hxa
    by_cases hxOne : x ≤ 1
    · exact hinit x ⟨hx, hxOne⟩
    · by_contra hnotx
      have hxBad : x ∈ bad := ⟨⟨(lt_of_not_ge hxOne).le, hxa.le.trans haUpper⟩,
        sub_nonneg.mpr (lt_of_not_ge hnotx).le⟩
      have hax := ha.2 hxBad
      linarith
  have hintF : IntervalIntegrable f volume (a - 1) a := by
    apply ContinuousOn.intervalIntegrable
    apply hcF.mono
    intro x hx
    rw [Set.uIcc_of_le (show a - 1 ≤ a by linarith)] at hx
    change (0 : Real) ≤ x
    linarith [hx.1]
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo (show a - 1 ≤ a by linarith) hintF
    ((continuous_const.mul iwaniecDickman_continuous).intervalIntegrable (a - 1) a)
    (fun x hx => hbefore x (by linarith [hx.1]) hx.2)
  change (∫ x in (a - 1)..a, f x) ≤ ∫ x in (a - 1)..a, 3 * iwaniecDickman x at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hm : f a < (1 / a) * (∫ x in (a - 1)..a, f x) := iwaniecAuxM_add_two_lt_dickman_average haOne
  rw [one_div_mul_eq_div, lt_div_iff₀ (show 0 < a by linarith)] at hm
  have hr := iwaniecDickman_window_identity haOne
  have hcMul := mul_le_mul_of_nonneg_left haBad (show 0 ≤ a by linarith)
  nlinarith

theorem iwaniecDickman_isBigO_auxM : iwaniecDickman =O[atTop] iwaniecAuxM := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
  have hr := iwaniecDickman_pos (s := s) (by linarith)
  have hm := iwaniecAuxM_pos hs
  simp only [Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hm, one_mul]
  exact (iwaniecDickman_lt_auxM hs).le

/-- Both actual G bounds are now attached to the same constructed rho,
with the source shift retained in the upper bound. -/
theorem iwaniecAuxG_dickman_sandwich (rank : Nat) {s : Real} (hs : 3 ≤ s) :
    iwaniecDickman s / 3 < iwaniecAuxG rank s ∧
      iwaniecAuxG rank s < 2 * iwaniecDickman (s - 2) := by
  have hG := iwaniecAuxG_bounds rank (s := s) (by linarith)
  have hlow := iwaniecDickman_lt_auxM (s := s) (by linarith)
  have hhigh := iwaniecAuxM_add_two_lt_three_dickman (s := s - 2) (by linarith)
  rw [sub_add_cancel] at hhigh
  constructor <;> linarith [hG.1, hG.2]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxSharpSandwich -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecAuxSharpLowerLog (s : Real) : Real :=
  (Real.log (iwaniecDickman s) - Real.log 3 + iwaniecAuxSharpExponent s) / s

def iwaniecAuxSharpUpperLog (s : Real) : Real :=
  (Real.log 2 + Real.log (iwaniecDickman (s - 2)) + iwaniecAuxSharpExponent s) / s

theorem tendsto_iwaniecAuxSharpLowerLog : Tendsto iwaniecAuxSharpLowerLog atTop (nhds 1) := by
  have h := tendsto_iwaniecDickmanSharpCorrection.sub
    ((tendsto_const_nhds (x := Real.log 3)).div_atTop tendsto_id)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards with s
  simp only [id_eq]
  unfold iwaniecDickmanSharpCorrection iwaniecAuxSharpLowerLog
  ring

theorem tendsto_iwaniecAuxSharpUpperLog : Tendsto iwaniecAuxSharpUpperLog atTop (nhds 1) := by
  have h := (((tendsto_iwaniecDickmanSharpCorrection.comp iwaniec_tendsto_sub_two).mul iwaniec_tendsto_shift_ratio).add
    iwaniecAuxSharpExponent_shift_difference).add ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_id)
  simp only [mul_one, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (3 : Real)] with s hs
  simp only [Function.comp_apply, id_eq]
  unfold iwaniecDickmanSharpCorrection iwaniecAuxSharpUpperLog
  field_simp [show s - 2 ≠ 0 by linarith]
  <;> ring

theorem iwaniecAuxG_log_sandwich (rank : Nat) {s : Real} (hs : 3 ≤ s) :
    Real.log (iwaniecDickman s) - Real.log 3 < Real.log (iwaniecAuxG rank s) ∧
      Real.log (iwaniecAuxG rank s) < Real.log 2 + Real.log (iwaniecDickman (s - 2)) := by
  have hρ := iwaniecDickman_pos (s := s) (by linarith)
  have hlag := iwaniecDickman_pos (s := s - 2) (by linarith)
  have hG := iwaniecAuxG_dickman_sandwich rank hs
  have hlo := Real.log_lt_log (div_pos hρ (by norm_num : (0 : Real) < 3)) hG.1
  have hhi := Real.log_lt_log (iwaniecAuxG_pos rank (by linarith : 2 ≤ s)) hG.2
  rw [Real.log_div hρ.ne' (by norm_num : (3 : Real) ≠ 0)] at hlo
  rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hlag.ne'] at hhi
  exact ⟨hlo, hhi⟩

theorem iwaniecAuxG_normalized_log_sandwich (rank : Nat) {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxSharpLowerLog s < (Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s) / s ∧
      (Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s) / s < iwaniecAuxSharpUpperLog s := by
  have h := iwaniecAuxG_log_sandwich rank hs
  have hs0 : 0 < s := by linarith
  constructor
  · exact div_lt_div_of_pos_right (by linarith [h.1]) hs0
  · exact div_lt_div_of_pos_right (by linarith [h.2]) hs0

/-- One common eventual set for every rank, obtained from the source's
rank-independent Dickman sandwich and the actual s-2 transport. -/
theorem eventually_iwaniecAuxG_sharp_log_bounds :
    ∀ᶠ s : Real in atTop, ∀ rank : Nat,
      s / 2 ≤ Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s ∧
      Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s ≤ 2 * s := by
  have hlo := tendsto_iwaniecAuxSharpLowerLog.eventually (Ioi_mem_nhds (show (1 / 2 : Real) < 1 by norm_num))
  have hhi := tendsto_iwaniecAuxSharpUpperLog.eventually (Iio_mem_nhds (show (1 : Real) < 2 by norm_num))
  filter_upwards [eventually_ge_atTop (3 : Real), hlo, hhi] with s hs hlow hhigh
  intro rank
  have hs0 : 0 < s := by linarith
  have h := iwaniecAuxG_normalized_log_sandwich rank hs
  have hl := (lt_div_iff₀ hs0).mp (lt_trans hlow h.1)
  have hh := (div_lt_iff₀ hs0).mp (lt_trans h.2 hhigh)
  exact ⟨by linarith, hh.le⟩

theorem eventually_iwaniecAuxG_sharp_exponential_bounds :
    ∀ᶠ s : Real in atTop, ∀ rank : Nat,
      Real.exp (s / 2) ≤ iwaniecAuxG rank s * Real.exp (iwaniecAuxSharpExponent s) ∧
      iwaniecAuxG rank s * Real.exp (iwaniecAuxSharpExponent s) ≤ Real.exp (2 * s) := by
  filter_upwards [eventually_iwaniecAuxG_sharp_log_bounds, eventually_ge_atTop (2 : Real)] with s hs htwo
  intro rank
  have hG := iwaniecAuxG_pos rank htwo
  have he : Real.exp (Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s) =
      iwaniecAuxG rank s * Real.exp (iwaniecAuxSharpExponent s) := by rw [Real.exp_add, Real.exp_log hG]
  constructor
  · simpa only [he] using Real.exp_le_exp.mpr (hs rank).1
  · simpa only [he] using Real.exp_le_exp.mpr (hs rank).2

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxSharpCompact -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- A single compact bound for both literal parity profiles, hence for
every rank at once. No rank-dependent compactness fixedValue is selected. -/
theorem iwaniecAuxG_sharp_log_compact_bound (S : Real) :
    ∃ B : Real, 0 < B ∧ ∀ rank : Nat, ∀ s ∈ Set.Icc (2 : Real) S,
      |Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s| ≤ B := by
  have hset : Set.Icc (2 : Real) S ⊆ Set.Ioi (1 : Real) := by intro s hs; change 1 < s; linarith [hs.1]
  have hcL : ContinuousOn (fun s : Real => Real.log (iwaniecAuxLower s) + iwaniecAuxSharpExponent s) (Set.Icc 2 S) :=
    ((iwaniecAuxLower_continuousOn.mono hset).log (fun s hs => (iwaniecAuxLower_pos hs.1).ne')).add
      (iwaniecAuxSharpExponent_continuousOn.mono hset)
  have hcU : ContinuousOn (fun s : Real => Real.log (iwaniecAuxUpper s) + iwaniecAuxSharpExponent s) (Set.Icc 2 S) :=
    ((iwaniecAuxUpper_continuousOn.mono hset).log (fun s hs => (iwaniecAuxUpper_pos (by linarith [hs.1])).ne')).add
      (iwaniecAuxSharpExponent_continuousOn.mono hset)
  obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcL
  obtain ⟨BU, hBU⟩ := isCompact_Icc.exists_bound_of_continuousOn hcU
  refine ⟨|BL| + |BU| + 1, by positivity, ?_⟩
  intro rank s hs
  by_cases hr : Even rank
  · rw [iwaniecAuxG, if_pos hr]
    have h := hBL s hs
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self BL, abs_nonneg BU]
  · rw [iwaniecAuxG, if_neg hr]
    have h := hBU s hs
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self BU, abs_nonneg BL]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryLemmaNine -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxG_sharp_log_bound :
    ∃ C : Real, 0 < C ∧ ∀ rank : Nat, ∀ s : Real, 2 ≤ s →
      |Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s| ≤ C * s := by
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp eventually_iwaniecAuxG_sharp_log_bounds
  let S := max S₀ 3
  obtain ⟨B, hB, hcompact⟩ := iwaniecAuxG_sharp_log_compact_bound S
  let C := max (2 : Real) B
  have hC2 : 2 ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  have hC : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro rank s hs
  by_cases hsS : s ≤ S
  · have h := hcompact rank s ⟨hs, hsS⟩
    have hCs : C ≤ C * s := by nlinarith
    exact h.trans (hBC.trans hCs)
  · have hlarge : S₀ ≤ s := (le_max_left S₀ 3).trans (lt_of_not_ge hsS).le
    have h := hS₀ s hlarge rank
    have hnonneg : 0 ≤ Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s := by linarith [h.1]
    rw [abs_of_nonneg hnonneg]
    exact h.2.trans (mul_le_mul_of_nonneg_right hC2 (by linarith))

/-- Full rank-uniform two-sided exponential form of source Lemma 9,
including the common initial domain s>=2. -/
theorem iwaniecAuxiliary_lemma_nine :
    ∃ C : Real, 0 < C ∧ ∀ rank : Nat, ∀ s : Real, 2 ≤ s →
      Real.exp (-C * s) ≤ iwaniecAuxG rank s * Real.exp (s * Real.log s + s * Real.log (Real.log s)) ∧
      iwaniecAuxG rank s * Real.exp (s * Real.log s + s * Real.log (Real.log s)) ≤ Real.exp (C * s) := by
  obtain ⟨C, hC, hbound⟩ := iwaniecAuxG_sharp_log_bound
  refine ⟨C, hC, ?_⟩
  intro rank s hs
  have h := abs_le.mp (hbound rank s hs)
  have hG := iwaniecAuxG_pos rank hs
  have he : Real.exp (Real.log (iwaniecAuxG rank s) + iwaniecAuxSharpExponent s) =
      iwaniecAuxG rank s * Real.exp (s * Real.log s + s * Real.log (Real.log s)) := by
    rw [Real.exp_add, Real.exp_log hG]
    rfl
  constructor
  · have hx := Real.exp_le_exp.mpr h.1
    simpa only [he, neg_mul] using hx
  · simpa only [he] using Real.exp_le_exp.mpr h.2

theorem iwaniecAuxG_sharp_decay_bounds :
    ∃ C : Real, 0 < C ∧ ∀ rank : Nat, ∀ s : Real, 2 ≤ s →
      Real.exp (-iwaniecAuxSharpExponent s - C * s) ≤ iwaniecAuxG rank s ∧
      iwaniecAuxG rank s ≤ Real.exp (-iwaniecAuxSharpExponent s + C * s) := by
  obtain ⟨C, hC, hbound⟩ := iwaniecAuxG_sharp_log_bound
  refine ⟨C, hC, ?_⟩
  intro rank s hs
  have h := abs_le.mp (hbound rank s hs)
  have hG := iwaniecAuxG_pos rank hs
  constructor
  · have hx := Real.exp_le_exp.mpr (show -iwaniecAuxSharpExponent s - C * s ≤ Real.log (iwaniecAuxG rank s) by linarith [h.1])
    simpa only [Real.exp_log hG] using hx
  · have hx := Real.exp_le_exp.mpr (show Real.log (iwaniecAuxG rank s) ≤ -iwaniecAuxSharpExponent s + C * s by linarith [h.2])
    simpa only [Real.exp_log hG] using hx

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAFarRelative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniec_far_log_loss :
    ∀ᶠ level : Real in atTop, 1 < Real.log level ∧
      8 * Real.log (Real.log level) ≤ iwaniecPaperXi level := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_iwaniecPaperXi_div_loglog_atTop.eventually_ge_atTop 8] with level hL hratio
  exact ⟨hL, (le_div_iff₀ (Real.log_pos hL)).mp hratio⟩

/-- The actual xi-1 count, compared with the full s-dependent majorant
on both sides of the source's xi/2 split. -/
theorem eventually_iwaniecPaperA_far_relative_bound :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart (rank + 1) ≤ s → s ≤ iwaniecPaperXi level →
      (iwaniecPaperA rank level (iwaniecPaperXi level - 1) : Real) ≤
        (iwaniecAuxWeightPower level s * iwaniecAuxG (rank + 1) s / Real.log level ^ 4) * level := by
  obtain ⟨D, hD, hG⟩ := iwaniecAuxG_sharp_decay_bounds
  let C := max (max D (5 * Real.log 128)) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCW : 5 * Real.log 128 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 ≤ C := by linarith
  have hGlower (rank : Nat) (t : Real) (ht : 2 ≤ t) :
      Real.exp (-t * Real.log t - t * Real.log (Real.log t) - C * t) ≤ iwaniecAuxG rank t := by
    have hh := (hG rank t ht).1
    have hm := mul_le_mul_of_nonneg_right hDC (show 0 ≤ t by linarith)
    have he := Real.exp_le_exp.mpr
      (show -t * Real.log t - t * Real.log (Real.log t) - C * t ≤ -iwaniecAuxSharpExponent t - D * t by
        unfold iwaniecAuxSharpExponent
        linarith only [hm])
    exact he.trans hh
  obtain ⟨S, hS3, hanti⟩ := exists_iwaniecFarHighExponent_antitone hC
  have hcomparisons := tendsto_iwaniecPaperXi_atTop.eventually (eventually_iwaniec_far_exponent_comparisons C)
  filter_upwards [eventually_iwaniecPaperA_far_point_source_bound, eventually_iwaniecFar_log_comparisons,
    eventually_iwaniec_far_log_loss, hcomparisons,
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop (max (2 * S) 6)]
    with level hcount hlogs hloss hcomp hxi
  have hy := hlogs.1
  let ξ := iwaniecPaperXi level
  have hξ6 : 6 ≤ ξ := (le_max_right _ _).trans hxi
  have hξS : 2 * S ≤ ξ := (le_max_left _ _).trans hxi
  have hξ0 : 0 < ξ := by linarith
  have hlogξ1 : 1 ≤ Real.log ξ := by
    have he : Real.exp 1 ≤ ξ := Real.exp_one_lt_three.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  refine ⟨hy, ?_⟩
  intro rank s hs hsξ
  have hExp : Real.exp (-ξ * Real.log ξ + ξ * Real.log (Real.log ξ) + 2 * ξ) ≤
      iwaniecAuxWeightPower level s * iwaniecAuxG (rank + 1) s / Real.log level ^ 4 := by
    by_cases hsmall : s ≤ ξ / 2
    · have hscale : 4 * Real.log (Real.log level) ≤ C * ξ := by
        have hh := mul_le_mul_of_nonneg_right hC1 hξ0.le
        nlinarith only [hloss.2, hh, hξ0]
      have hpoint := iwaniecFar_small_parameter_compare (rank + 1) hy hC hξ6 hlogξ1 hs hsmall hscale
        (hGlower (rank + 1) (ξ / 2) (by linarith))
      exact hcomp.2.1.le.trans hpoint
    · have hhalf : ξ / 2 ≤ s := le_of_not_ge hsmall
      obtain ⟨hs3, hloglo, hloghi⟩ := hlogs.2.2 s hhalf hsξ
      have hs0 : 0 ≤ s := by linarith
      have hWbase := iwaniecFar_weight_power_lower hy hs3 hlogs.2.1 hhalf hloglo hloghi
      have hCmul := mul_le_mul_of_nonneg_right hCW hs0
      have hW : Real.exp (3 * s * Real.log (Real.log s) - C * s) ≤ iwaniecAuxWeightPower level s :=
        (Real.exp_le_exp.mpr (by linarith only [hCmul])).trans hWbase
      have hscale : 4 * Real.log (Real.log level) ≤ C * s := by
        have hh := mul_le_mul_of_nonneg_right hC1 hs0
        nlinarith only [hloss.2, hhalf, hh]
      have hpoint := iwaniecFar_large_parameter_compare (rank + 1) hy hs3 hscale
        (hGlower (rank + 1) s (by linarith)) hW
      have hsS : S ≤ s := by linarith
      have hξSS : S ≤ ξ := by linarith
      have horder := hanti hsS hξSS hsξ
      exact hcomp.2.2.le.trans ((Real.exp_le_exp.mpr horder).trans hpoint)
  have hscaled := mul_le_mul_of_nonneg_left hExp (show 0 ≤ level by linarith)
  have hh := (hcount rank).trans hscaled
  convert hh using 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQFarRelativeScalar -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem iwaniecFar_small_parameter_compare_unweighted (rank : Nat)
    {level C ξ s : Real} (hy : 1 < level) (hC : 0 ≤ C) (hξ : 6 ≤ ξ)
    (hlogξ : 1 ≤ Real.log ξ) (hs : iwaniecAuxGStart rank ≤ s) (hhalf : s ≤ ξ / 2)
    (hscale : 4 * Real.log (Real.log level) ≤ C * ξ)
    (hG : Real.exp (-(ξ / 2) * Real.log (ξ / 2) - (ξ / 2) * Real.log (Real.log (ξ / 2)) - C * (ξ / 2)) ≤
      iwaniecAuxG rank (ξ / 2)) :
    Real.exp (-(ξ / 2) * Real.log ξ - ξ * Real.log (Real.log ξ) - 2 * C * ξ) ≤
      iwaniecAuxG rank s / Real.log level ^ 4 := by
  have hL := Real.log_pos hy
  have hξ0 : 0 < ξ := by linarith
  have hhalf0 : 0 < ξ / 2 := by linarith
  have hloghalf : 0 < Real.log (ξ / 2) := Real.log_pos (by linarith)
  have hlogOrder := Real.log_le_log hhalf0 (show ξ / 2 ≤ ξ by linarith)
  have hloglogOrder := Real.log_le_log hloghalf hlogOrder
  have hloglog0 : 0 ≤ Real.log (Real.log ξ) := Real.log_nonneg hlogξ
  have hterm1 := mul_le_mul_of_nonneg_left hlogOrder hhalf0.le
  have hterm2a := mul_le_mul_of_nonneg_left hloglogOrder hhalf0.le
  have hterm2b := mul_le_mul_of_nonneg_right (show ξ / 2 ≤ ξ by linarith) hloglog0
  have hterm2 := hterm2a.trans hterm2b
  have hterm3 := mul_le_mul_of_nonneg_left (show ξ / 2 ≤ ξ by linarith) hC
  have hexponent :
      (-(ξ / 2) * Real.log ξ - ξ * Real.log (Real.log ξ) - 2 * C * ξ) +
        4 * Real.log (Real.log level) ≤
      -(ξ / 2) * Real.log (ξ / 2) - (ξ / 2) * Real.log (Real.log (ξ / 2)) - C * (ξ / 2) := by
    nlinarith only [hterm1, hterm2, hterm3, hscale]
  have hGorder := iwaniecAuxG_antitoneOn_exactDomain rank hs (hs.trans hhalf) hhalf
  have hGsource := hG.trans hGorder
  have hnormalized : Real.exp (-(ξ / 2) * Real.log ξ - ξ * Real.log (Real.log ξ) - 2 * C * ξ) ≤
      iwaniecAuxG rank s / Real.log level ^ 4 := by
    apply (le_div_iff₀ (pow_pos hL 4)).mpr
    rw [iwaniec_log_four_power_exp hL, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr hexponent).trans hGsource
  exact hnormalized

/-- Source scalar comparison on both sides of xi/2. The small-s
branch retains the stronger bound without the weight-power factor. -/
theorem eventually_iwaniecQFar_source_scalar :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi level →
      Real.exp (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) +
        iwaniecPaperXi level * Real.log (Real.log (iwaniecPaperXi level)) + 2 * iwaniecPaperXi level) ≤
      (if s ≤ iwaniecPaperXi level / 2 then iwaniecAuxG rank s / Real.log level ^ 4
       else iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4) := by
  obtain ⟨D, hD, hG⟩ := iwaniecAuxG_sharp_decay_bounds
  let C := max (max D (5 * Real.log 128)) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCW : 5 * Real.log 128 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 ≤ C := by linarith
  have hGlower (rank : Nat) (t : Real) (ht : 2 ≤ t) :
      Real.exp (-t * Real.log t - t * Real.log (Real.log t) - C * t) ≤ iwaniecAuxG rank t := by
    have hh := (hG rank t ht).1
    have hm := mul_le_mul_of_nonneg_right hDC (show 0 ≤ t by linarith)
    have he := Real.exp_le_exp.mpr
      (show -t * Real.log t - t * Real.log (Real.log t) - C * t ≤ -iwaniecAuxSharpExponent t - D * t by
        unfold iwaniecAuxSharpExponent
        linarith only [hm])
    exact he.trans hh
  obtain ⟨S, hS3, hanti⟩ := exists_iwaniecFarHighExponent_antitone hC
  have hcomparisons := tendsto_iwaniecPaperXi_atTop.eventually (eventually_iwaniec_far_exponent_comparisons C)
  filter_upwards [eventually_iwaniecFar_log_comparisons,
    eventually_iwaniec_far_log_loss, hcomparisons,
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop (max (2 * S) 6)]
    with level hlogs hloss hcomp hxi
  have hy := hlogs.1
  let ξ := iwaniecPaperXi level
  have hξ6 : 6 ≤ ξ := (le_max_right _ _).trans hxi
  have hξS : 2 * S ≤ ξ := (le_max_left _ _).trans hxi
  have hξ0 : 0 < ξ := by linarith
  have hlogξ1 : 1 ≤ Real.log ξ := by
    have he : Real.exp 1 ≤ ξ := Real.exp_one_lt_three.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  refine ⟨hy, ?_⟩
  intro rank s hs hsξ
  have hExp : Real.exp (-ξ * Real.log ξ + ξ * Real.log (Real.log ξ) + 2 * ξ) ≤
      (if s ≤ ξ / 2 then iwaniecAuxG rank s / Real.log level ^ 4
       else iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4) := by
    by_cases hsmall : s ≤ ξ / 2
    · rw [if_pos hsmall]
      have hscale : 4 * Real.log (Real.log level) ≤ C * ξ := by
        have hh := mul_le_mul_of_nonneg_right hC1 hξ0.le
        nlinarith only [hloss.2, hh, hξ0]
      have hpoint := iwaniecFar_small_parameter_compare_unweighted rank hy hC hξ6 hlogξ1 hs hsmall hscale
        (hGlower rank (ξ / 2) (by linarith))
      exact hcomp.2.1.le.trans hpoint
    · rw [if_neg hsmall]
      have hhalf : ξ / 2 ≤ s := le_of_not_ge hsmall
      obtain ⟨hs3, hloglo, hloghi⟩ := hlogs.2.2 s hhalf hsξ
      have hs0 : 0 ≤ s := by linarith
      have hWbase := iwaniecFar_weight_power_lower hy hs3 hlogs.2.1 hhalf hloglo hloghi
      have hCmul := mul_le_mul_of_nonneg_right hCW hs0
      have hW : Real.exp (3 * s * Real.log (Real.log s) - C * s) ≤ iwaniecAuxWeightPower level s :=
        (Real.exp_le_exp.mpr (by linarith only [hCmul])).trans hWbase
      have hscale : 4 * Real.log (Real.log level) ≤ C * s := by
        have hh := mul_le_mul_of_nonneg_right hC1 hs0
        nlinarith only [hloss.2, hhalf, hh]
      have hpoint := iwaniecFar_large_parameter_compare rank hy hs3 hscale
        (hGlower rank s (by linarith)) hW
      have hsS : S ≤ s := by linarith
      have hξSS : S ≤ ξ := by linarith
      have horder := hanti hsS hξSS hsξ
      exact hcomp.2.2.le.trans ((Real.exp_le_exp.mpr horder).trans hpoint)
  exact hExp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQFarRelative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


/-- The source's two far-tail comparisons, now applied to the actual
Q mass with its correct G_r index and no extra factor of level. -/
theorem eventually_iwaniecPaperQ_far_relative_piecewise :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi level →
      iwaniecPaperQ rank level (iwaniecPaperXi level - 1) <
        (if s ≤ iwaniecPaperXi level / 2 then iwaniecAuxG rank s / Real.log level ^ 4
         else iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4) := by
  filter_upwards [eventually_iwaniecPaperQ_far_source_bound, eventually_iwaniecQFar_source_scalar]
    with level hQ hscalar
  refine ⟨hQ.1, ?_⟩
  intro rank s hs hsxi
  exact (hQ.2 rank).trans_le (hscalar.2 rank s hs hsxi)

theorem eventually_iwaniecPaperQ_far_relative_bound :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi level →
      iwaniecPaperQ rank level (iwaniecPaperXi level - 1) <
        iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4 := by
  filter_upwards [eventually_iwaniecPaperQ_far_relative_piecewise] with level hfar
  refine ⟨hfar.1, ?_⟩
  intro rank s hs hsxi
  have hh := hfar.2 rank s hs hsxi
  by_cases hsmall : s ≤ iwaniecPaperXi level / 2
  · rw [if_pos hsmall] at hh
    have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
    have hW : 1 ≤ iwaniecAuxWeightPower level s :=
      Real.one_le_rpow (iwaniecAuxWeightBase_one_le level (hstart.trans hs)) (by linarith)
    have hG : 0 ≤ iwaniecAuxG rank s := (iwaniecAuxG_pos_exactDomain rank hs).le
    have hWG : iwaniecAuxG rank s ≤ iwaniecAuxWeightPower level s * iwaniecAuxG rank s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW hG
    exact hh.trans_le (div_le_div_of_nonneg_right hWG (pow_nonneg (Real.log_pos hfar.1).le 4))
  · rwa [if_neg hsmall] at hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecInductionRankSlack -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniec_source_four_six {C : Real} (hC : 0 ≤ C) :
    ∀ᶠ level : Real in atTop, 1 < Real.log level ∧
      (1 - Real.log (Real.log level) ^ 2 / (4 * Real.log level ^ 2)) *
        (1 + 4 * C / Real.log level ^ 2) * iwaniecAuxWeightPower level iwaniecAuxSZero < 1 := by
  let K := 10 * iwaniecAuxSZero ^ 3 * Real.log iwaniecAuxSZero ^ 5
  let D := 4 * C + K + (4 * C) * K
  have hs0 : 1 ≤ iwaniecAuxSZero := by linarith [iwaniecAuxSZero_large]
  have hK : 0 ≤ K := by have hh := Real.log_nonneg hs0; dsimp [K]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [eventually_iwaniecWeightPower_fixed_linear_bound hs0,
    Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2 * (D + 1))]
    with level hweight hL hlarge
  let L := Real.log level
  let q := 1 / L ^ 2
  let v := Real.log L ^ 2 / 4
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hq : 0 < q := one_div_pos.mpr (sq_pos_of_pos hLpos)
  have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL.le
  have hq1 : q ≤ 1 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 1) hLsq
    simpa only [one_div_one] using hh
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
  have hlogle : Real.log L ≤ L := by have hh := Real.log_le_sub_one_of_pos hLpos; linarith
  have hlogsq : Real.log L ^ 2 ≤ L ^ 2 := by nlinarith only [hlog0, hlogle]
  have hvq : v * q ≤ 1 := by
    have hh : Real.log L ^ 2 / (4 * L ^ 2) ≤ 1 :=
      (div_le_one₀ (by positivity : 0 < 4 * L ^ 2)).mpr (by nlinarith only [hlogsq, sq_nonneg L])
    convert hh using 1 <;> dsimp [v, q] <;> ring
  have hDlarge : D < v := by
    have hsquare := pow_le_pow_left₀ (show 0 ≤ 2 * (D + 1) by positivity) hlarge 2
    change D < Real.log L ^ 2 / 4
    change (2 * (D + 1)) ^ 2 ≤ Real.log L ^ 2 at hsquare
    nlinarith only [hsquare, hD, sq_nonneg D]
  have hscalar := iwaniec_induction_slack_scalar hq hq1 (show 0 ≤ 4 * C by positivity) hK hvq hDlarge
  have hW : iwaniecAuxWeightPower level iwaniecAuxSZero ≤ 1 + K * q := by
    have hh := hweight.2
    convert hh using 1 <;> dsimp [K, q, L] <;> ring
  have hm := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (show 0 ≤ 1 - v * q by linarith) (show 0 ≤ 1 + 4 * C * q by positivity))
  refine ⟨hL, ?_⟩
  have hh := hm.trans_lt hscalar
  convert hh using 1 <;> dsimp [v, q, L] <;> ring

theorem iwaniecRankRatio_step_identity (n : Nat) :
    (n : Real) / ((n : Real) + 1) =
      (((n : Real) + 1) / ((n : Real) + 2)) * (1 - 1 / ((n : Real) + 1) ^ 2) := by
  field_simp
  <;> ring

theorem iwaniecRankRange_inverse_square {L : Real} (hL : 1 < L) (n : Nat)
    (hn : (n : Real) + 1 ≤ 2 * L / Real.log L) :
    Real.log L ^ 2 / (4 * L ^ 2) ≤ 1 / ((n : Real) + 1) ^ 2 := by
  have hlog := Real.log_pos hL
  have hprod := (le_div_iff₀ hlog).mp hn
  have hsq := pow_le_pow_left₀ (show 0 ≤ ((n : Real) + 1) * Real.log L by positivity) hprod 2
  apply (div_le_div_iff₀ (show 0 < 4 * L ^ 2 by positivity) (show 0 < ((n : Real) + 1) ^ 2 by positivity)).mpr
  nlinarith only [hsq]

theorem eventually_iwaniec_rank_step_absorption {C : Real} (hC : 0 ≤ C) :
    ∀ᶠ level : Real in atTop, ∀ n : Nat,
      (n : Real) + 1 ≤ 2 * Real.log level / Real.log (Real.log level) →
      ((n : Real) / ((n : Real) + 1)) * (1 + 4 * C / Real.log level ^ 2) *
        iwaniecAuxWeightPower level iwaniecAuxSZero < ((n : Real) + 1) / ((n : Real) + 2) := by
  filter_upwards [eventually_iwaniec_source_four_six hC] with level hlevel
  intro n hn
  have hsmall := iwaniecRankRange_inverse_square hlevel.1 n hn
  have hweight : 0 ≤ iwaniecAuxWeightPower level iwaniecAuxSZero :=
    (iwaniecAuxWeightPower_pos level (by linarith [iwaniecAuxSZero_large])).le
  have hsecond : 0 ≤ 1 + 4 * C / Real.log level ^ 2 := by positivity
  have hfirst := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) hsecond) hweight
  have hstep : 0 < ((n : Real) + 1) / ((n : Real) + 2) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hfirst hstep.le
  have hstrict := mul_lt_mul_of_pos_left hlevel.2 hstep
  have hh := hbound.trans_lt hstrict
  rw [iwaniecRankRatio_step_identity n]
  convert hh using 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAChildCountSum -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecPaperChildMajorantTerm (rank : Nat) (level : Real) (p : Nat) : Real :=
  (iwaniecAuxWeightPower (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real)) *
    iwaniecAuxG rank (Real.log (level / (p : Real)) / Real.log (p : Real)) /
      Real.log (level / (p : Real)) ^ 2) * (level / (p : Real))

/-- This consumes the actual rank-n induction hypothesis on every child;
the y/p and xi(y/p) conditions are proved by the domain transport. -/
theorem iwaniecPaperA_child_count_sum_le (n : Nat) {C level s : Real}
    (hy : 1 < level) (hξ : iwaniecAuxSZero ≤ iwaniecPaperXi level)
    (hs : iwaniecCorollaryThreeDomainStart (n + 1) ≤ s)
    (hIH : ∀ y t : Real, 1 < y → iwaniecAuxGStart (n + 1) ≤ t → t ≤ iwaniecPaperXi y →
      (iwaniecPaperA n y t : Real) ≤ iwaniecPaperAMajorant C n y t) :
    ((∑ p ∈ iwaniecStrictPrimeBand
      (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
      iwaniecPaperA n (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) : Nat) : Real) ≤
      (C * ((n : Real) / ((n : Real) + 1))) *
      ∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        iwaniecPaperChildMajorantTerm (n + 1) level p := by
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨hchild, hstart, hxi⟩ := iwaniecPaperBand_child_domain (n + 1) hy hξ hs hp
  have hh := hIH (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real)) hchild hstart hxi
  rw [← iwaniecPaperChild_logParameter (show 0 < level by linarith) hprime]
  convert hh using 1 <;> unfold iwaniecPaperAMajorant iwaniecPaperChildMajorantTerm <;> ring

theorem iwaniec_rank_ratio_ge_half {n : Nat} (hn : 1 ≤ n) :
    (1 / 2 : Real) ≤ (n : Real) / ((n : Real) + 1) := by
  have hnR : (1 : Real) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (show 0 < (n : Real) + 1 by positivity)).mpr
  linarith only [hnR]

theorem iwaniec_middle_step_budget {B q C f W : Real}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hC : 2 ≤ C) (hf : (1 / 2 : Real) ≤ f) (hW : 1 ≤ W) :
    B * q + C * f * (B * W * (1 + q)) ≤ C * B * (f * (1 + 4 * q) * W) := by
  have hC0 : 0 ≤ C := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hCf : 1 ≤ C * f := by
    have hh := mul_le_mul hC hf (by norm_num : (0 : Real) ≤ 1 / 2) hC0
    nlinarith only [hh]
  have hCfW : 1 ≤ C * f * W := by
    have hh := mul_le_mul hCf hW (by norm_num : (0 : Real) ≤ 1) (mul_nonneg hC0 hf0)
    simpa only [one_mul] using hh
  have hpaid := mul_le_mul_of_nonneg_right hCfW (mul_nonneg hB hq)
  have hpositive : 0 ≤ C * f * B * W * q := by positivity
  nlinarith only [hpaid, hpositive]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQMiddleBudget -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecPaperQ_successor_antitone_high (rank : Nat) {level s T : Real}
    (hy : 1 < level) (hs : 4 ≤ s) (hsT : s ≤ T) :
    iwaniecPaperQ (rank + 1) level T ≤ iwaniecPaperQ (rank + 1) level s := by
  have hstart : iwaniecCorollaryThreeDomainStart rank ≤ s :=
    (iwaniecCorollaryThreeDomainStart_bounds rank).2.trans (by linarith)
  have hrec := iwaniecPaperQ_successor_band_recursion rank hy hstart hsT (hs.trans hsT)
  rw [iwaniecPaperD2_eq_zero_of_four_le hy hs, ite_self, add_zero] at hrec
  have hsum : 0 ≤ ∑ p ∈ iwaniecStrictPrimeBand
      (Real.exp (Real.log level / T)) (Real.exp (Real.log level / s)),
      iwaniecPaperQ rank (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
    apply Finset.sum_nonneg
    intro p _hp
    exact div_nonneg (iwaniecPaperQ_nonneg _ _ _) (Nat.cast_nonneg p)
  linarith only [hrec, hsum]

theorem iwaniecQ_middle_step_budget {B q C f W : Real}
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hC : 2 ≤ C) (hf : (1 / 2 : Real) ≤ f) (hW : 1 ≤ W) :
    5 * B * q + C * f * (B * W * (1 + q)) ≤ C * B * (f * (1 + 8 * q) * W) := by
  have hC0 : 0 ≤ C := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hCf : 1 ≤ C * f := by
    have hh := mul_le_mul hC hf (by norm_num : (0 : Real) ≤ 1 / 2) hC0
    nlinarith only [hh]
  have hCfW : 1 ≤ C * f * W := by
    have hh := mul_le_mul hCf hW (by norm_num : (0 : Real) ≤ 1) (mul_nonneg hC0 hf0)
    simpa only [one_mul] using hh
  have hpaid := mul_le_mul_of_nonneg_right hCfW (mul_nonneg hB hq)
  have hpositive : 0 ≤ C * f * B * W * q := by positivity
  nlinarith only [hpaid, hpositive]

theorem iwaniecQ_inv_four_le_weighted (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecAuxG rank s / Real.log level ^ 4 ≤
      (iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 2) *
        (Real.log level ^ 2)⁻¹ := by
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hs1 := hstart.trans hs
  have hW : 1 ≤ iwaniecAuxWeightPower level s :=
    Real.one_le_rpow (iwaniecAuxWeightBase_one_le level hs1) (by linarith)
  have hG := (iwaniecAuxG_pos_exactDomain rank hs).le
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hG)
    (pow_nonneg (Real.log_pos hy).le 4)
  simp only [one_mul] at hh
  convert hh using 1 <;> field_simp [(Real.log_pos hy).ne'] <;> ring

theorem iwaniec_exp_gamma_lt_three : Real.exp Real.eulerMascheroniConstant < 3 :=
  (Real.exp_lt_exp.mpr (show Real.eulerMascheroniConstant < 1 by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds])).trans Real.exp_one_lt_three

theorem eventually_iwaniecQ_far_normalized :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi level →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank level (iwaniecPaperXi level - 1) <
        3 * (iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 2) *
          (Real.log level ^ 2)⁻¹ := by
  filter_upwards [eventually_iwaniecPaperQ_far_relative_bound] with level hlevel
  refine ⟨hlevel.1, ?_⟩
  intro rank s hs hsξ
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hW := (iwaniecAuxWeightPower_pos level (hstart.trans hs)).le
  have hG := (iwaniecAuxG_pos_exactDomain rank hs).le
  have hmass := mul_lt_mul_of_pos_left (hlevel.2 rank s hs hsξ) (Real.exp_pos Real.eulerMascheroniConstant)
  have hscale := mul_le_mul_of_nonneg_right iwaniec_exp_gamma_lt_three.le
    (show 0 ≤ iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4 by positivity)
  have hh := hmass.trans_le hscale
  convert hh using 1 <;> field_simp [(Real.log_pos hlevel.1).ne'] <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQMiddleStep -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- The full middle-rank Q step, on the literal parity domain. The
rank-r induction hypothesis is consumed on every actual child y/p.
Both sides of the xi-1 cut and the fixedValue odd extension are included. -/
theorem eventually_iwaniecPaperQ_middle_step :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (C : Real) (n : Nat) (s : Real),
      2 ≤ C → 1 ≤ n → iwaniecAuxGStart (n + 1) ≤ s → s ≤ iwaniecPaperXi level →
      (n : Real) + 1 ≤ 2 * Real.log level / Real.log (Real.log level) →
      (∀ y t : Real, 1 < y → iwaniecAuxGStart n ≤ t → t ≤ iwaniecPaperXi y →
        Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ n y t < iwaniecPaperQMajorant C n y t) →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (n + 1) level s <
        iwaniecPaperQMajorant C (n + 1) level s := by
  obtain ⟨Kmain, Kerr, D, hKmain, hKerr, hD, hcombined⟩ := exists_iwaniecPaperQ_middle_expansion
  filter_upwards [eventually_iwaniecQ_prime_error_absorbed hKmain.le,
    eventually_iwaniecQ_d2_error_absorbed hD.le, eventually_iwaniecQ_far_normalized,
    eventually_iwaniec_rank_step_absorption (C := 2) (by norm_num),
    eventually_iwaniecXi_error_le_inv_log_sq (100 * Kerr),
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop iwaniecAuxSZero,
    Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with level hprime hbase hfar hslack herror hξ hlog
  have hy := hfar.1
  refine ⟨hy, ?_⟩
  intro C n s hC hn hs hsξ hnRange hIH
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hCpos : 0 < C := by linarith only [hC]
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let S := max (iwaniecCorollaryThreeDomainStart n) s
  let q := (L ^ 2)⁻¹
  let B := iwaniecAuxWeightPower level s * iwaniecAuxG (n + 1) s / L ^ 2
  let W₀ := iwaniecAuxWeightPower level iwaniecAuxSZero
  let f := (n : Real) / ((n : Real) + 1)
  let fp := ((n : Real) + 1) / ((n : Real) + 2)
  let F := iwaniecParitySieveProfile (n + 1) s / L
  have hL : 0 < L := Real.log_pos hy
  have hq : 0 ≤ q := inv_nonneg.mpr (sq_nonneg L)
  have hstart : 1 ≤ iwaniecAuxGStart (n + 1) := by unfold iwaniecAuxGStart; split <;> norm_num
  have hs1 : 1 ≤ s := hstart.trans hs
  have hW := iwaniecAuxWeightPower_pos level hs1
  have hG := iwaniecAuxG_pos_exactDomain (n + 1) hs
  have hB : 0 < B := by dsimp [B]; positivity
  have hF : 0 ≤ F := div_nonneg (iwaniecParitySieveProfile_nonneg_exactDomain (n + 1) hs) hL.le
  have hW₀1 : 1 ≤ W₀ := Real.one_le_rpow
    (iwaniecAuxWeightBase_one_le level (by linarith [iwaniecAuxSZero_large])) (by linarith [iwaniecAuxSZero_large])
  have hW₀ : 0 ≤ W₀ := by linarith
  have hf : (1 / 2 : Real) ≤ f := iwaniec_rank_ratio_ge_half hn
  have hf0 : 0 ≤ f := by linarith only [hf]
  have hfp : (1 / 2 : Real) ≤ fp := by
    have hh := iwaniec_rank_ratio_ge_half (show 1 ≤ n + 1 by omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : Real) + 1 = 2 by norm_num] using hh
  have hmainId : iwaniecPaperQMajorant C (n + 1) level s = F + C * fp * B := by
    unfold iwaniecPaperQMajorant
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : Real) + 1 = 2 by norm_num]
    dsimp [F, fp, B, L]
    ring
  obtain ⟨hQEq, hGEq, hFEq⟩ := iwaniecPaperQ_recursion_parameter n hs
  have hSdom : iwaniecCorollaryThreeDomainStart n ≤ S := le_max_left _ _
  have hDoms0 : iwaniecCorollaryThreeDomainStart n ≤ iwaniecAuxSZero := by
    have hh := (iwaniecCorollaryThreeDomainStart_bounds n).2
    linarith [iwaniecAuxSZero_large]
  have hSξ : S ≤ ξ := max_le (hDoms0.trans hξ) hsξ
  have hSstart : iwaniecAuxGStart (n + 1) ≤ S := hs.trans (le_max_right _ _)
  have hξfour : 4 ≤ ξ - 1 := by dsimp [ξ]; linarith [iwaniecAuxSZero_large]
  have hfarBound : Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (n + 1) level (ξ - 1) < 3 * B * q :=
    hfar.2 (n + 1) s hs hsξ
  rw [hmainId]
  by_cases hST : S ≤ ξ - 1
  · let E := Real.exp (-Real.sqrt (L / ξ))
    let e := 100 * Kerr * ξ ^ 2 * E
    let M := iwaniecAuxWeightPower level (max iwaniecAuxSZero S) * iwaniecAuxG (n + 1) S / L ^ 2
    have he : e ≤ q := herror.2
    have he0 : 0 ≤ e := by dsimp [e, E]; positivity
    have hmaxS : max iwaniecAuxSZero S = max iwaniecAuxSZero s := by
      dsimp [S]
      rw [← max_assoc, max_eq_left hDoms0]
    have hweight : iwaniecAuxWeightPower level (max iwaniecAuxSZero S) ≤ iwaniecAuxWeightPower level s * W₀ := by
      rw [hmaxS]
      exact iwaniecWeightPower_max_bound hs1
    have hM : M ≤ B * W₀ := by
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hweight hG.le) (sq_nonneg L)
      dsimp [M]
      rw [hGEq]
      convert hh using 1 <;> dsimp [B] <;> ring
    have hchild : C * f * (M * (1 + e)) ≤ C * f * (B * W₀ * (1 + q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hM (add_le_add le_rfl he) (by linarith only [he0]) (mul_nonneg hB.le hW₀))
        (mul_nonneg hC0 hf0)
    have hp : Kmain * iwaniecParityReciprocalLogWeight n L (Real.exp (L / S)) * E ≤ B * q := by
      have hh := hprime.2 n S hSdom hSξ
      rw [hGEq] at hh
      exact hh.trans (iwaniecQ_inv_four_le_weighted (n + 1) hy hs)
    have hd : (if Even (n + 1) ∧ S < 4 then D * Real.exp (-Real.sqrt (L / 6)) else 0) ≤ B * q := by
      have hh := hbase.2 (n + 1) S hSstart
      rw [hGEq] at hh
      exact hh.trans (iwaniecQ_inv_four_le_weighted (n + 1) hy hs)
    have hraw : Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (n + 1) level s ≤
        F + 5 * B * q + C * f * (B * W₀ * (1 + q)) := by
      rw [hQEq]
      have hh := hcombined C n level S hC0 hy hξ hSdom hST hIH
      rw [hFEq] at hh
      change Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (n + 1) level S ≤
        F + Kmain * iwaniecParityReciprocalLogWeight n L (Real.exp (L / S)) * E +
        C * f * (M * (1 + e)) +
        (if Even (n + 1) ∧ S < 4 then D * Real.exp (-Real.sqrt (L / 6)) else 0) +
        Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (n + 1) level (ξ - 1) at hh
      linarith only [hh, hp, hd, hchild, hfarBound.le]
    have hbudget := iwaniecQ_middle_step_budget hB.le hq hC hf hW₀1
    have hstep : f * (1 + 8 * q) * W₀ < fp := by
      have hh := hslack n hnRange
      convert hh using 1 <;> dsimp [f, fp, q, W₀, L] <;> ring
    have hscaled := mul_lt_mul_of_pos_left hstep (mul_pos hCpos hB)
    have hpaid : 5 * B * q + C * f * (B * W₀ * (1 + q)) < C * fp * B := by
      have hh := hbudget.trans_lt hscaled
      convert hh using 1 <;> ring
    linarith only [hraw, hpaid]
  · have horder := iwaniecPaperQ_successor_antitone_high n hy hξfour (le_of_not_ge hST)
    have hQfar : Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (n + 1) level s < 3 * B * q := by
      rw [hQEq]
      exact (mul_le_mul_of_nonneg_left horder (Real.exp_pos Real.eulerMascheroniConstant).le).trans_lt hfarBound
    have hqsmall : 3 * q ≤ 1 := by
      have hh : (3 : Real) / L ^ 2 ≤ 1 := (div_le_one₀ (sq_pos_of_pos hL)).mpr (by
        change 2 ≤ L at hlog
        nlinarith only [hlog])
      simpa only [q, div_eq_mul_inv] using hh
    have hCfp : 1 ≤ C * fp := by
      have hh := mul_le_mul hC hfp (by norm_num : (0 : Real) ≤ 1 / 2) hC0
      nlinarith only [hh]
    have hsmall := mul_le_mul_of_nonneg_left hqsmall hB.le
    have hpaid := mul_le_mul_of_nonneg_right hCfp hB.le
    nlinarith only [hQfar, hsmall, hpaid, hF]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQBaseRanks -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology MeasureTheory


theorem iwaniecGTwo_le_evenSeries {s : Real} (hs : 2 ≤ s) :
    iwaniecGTwo s ≤ iwaniecEvenSieveSeries s := by
  rw [iwaniecEvenSieveSeries_eq_integral_Ioi_add_gTwo hs]
  have hi : 0 ≤ ∫ t in Set.Ioi s, iwaniecOddSieveSeries (t - 1) / (t - 1) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (iwaniecOddSieveSeries_nonneg (by linarith [ht.out])) (by linarith [ht.out])
  linarith only [hi]

theorem iwaniecPaperQ_one_bound {C level s : Real}
    (hC : 0 < C) (hy : 1 < level) (hs : iwaniecAuxGStart 1 ≤ s) :
    Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ 1 level s < iwaniecPaperQMajorant C 1 level s := by
  rw [iwaniecPaperQ_one hy s, mul_zero]
  exact iwaniecPaperQMajorant_pos hC (by norm_num) hy hs

/-- The source r=2 base, directly from Lemma 16 and (4.3), before
the strong rank induction. No hypothesis at a smaller rank is needed. -/
theorem eventually_iwaniecPaperQ_two_base :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ C s : Real, 2 ≤ C → 2 ≤ s →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ 2 level s < iwaniecPaperQMajorant C 2 level s := by
  obtain ⟨D, hD, hbase⟩ := exists_iwaniecPaperQ_d2_correction_bound
  filter_upwards [eventually_iwaniecQ_d2_error_absorbed hD.le,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with level herror hlog
  have hy := herror.1
  refine ⟨hy, ?_⟩
  intro C s hC hs
  let L := Real.log level
  let B := iwaniecAuxWeightPower level s * iwaniecAuxG 2 s / L ^ 2
  let q := (L ^ 2)⁻¹
  let F := iwaniecParitySieveProfile 2 s / L
  have hL : 0 < L := Real.log_pos hy
  have hsdom : iwaniecAuxGStart 2 ≤ s := by norm_num [iwaniecAuxGStart]; exact hs
  have hW := iwaniecAuxWeightPower_pos level (by linarith : 1 ≤ s)
  have hG := iwaniecAuxG_pos_exactDomain 2 hsdom
  have hB : 0 < B := by dsimp [B]; positivity
  have hq1 : q ≤ 1 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 1)
      (show 1 ≤ L ^ 2 by change 2 ≤ L at hlog; nlinarith only [hlog])
    simpa only [one_div, inv_one] using hh
  have hb := hbase 2 level s hy hs
  have he := herror.2 2 s hsdom
  have hn := iwaniecQ_inv_four_le_weighted 2 hy hsdom
  have he' := he.trans hn
  simp only [even_two, if_true, true_and] at hb he'
  have hf : iwaniecGTwo s / L ≤ F := by
    simpa only [F, iwaniecParitySieveProfile, even_two, if_true] using
      div_le_div_of_nonneg_right (iwaniecGTwo_le_evenSeries hs) hL.le
  have hraw : Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ 2 level s ≤ F + B * q := by
    rw [iwaniecPaperQ_two_eq_d2]
    linarith only [hb, he', hf]
  have hfactor : (1 : Real) < C * (2 / 3) := by linarith only [hC]
  have hsmall := mul_le_mul_of_nonneg_left hq1 hB.le
  have hpaid := mul_lt_mul_of_pos_right hfactor hB
  have hmainId : iwaniecPaperQMajorant C 2 level s = F + C * (2 / 3) * B := by
    norm_num only [iwaniecPaperQMajorant, Nat.cast_ofNat]
    dsimp [F, B, L]
    ring
  rw [hmainId]
  nlinarith only [hraw, hsmall, hpaid]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAFactorialSaturation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecStrictList_head_ge_length
    (p : Nat) (tail : List Nat)
    (horder : (p :: tail).Pairwise (fun a b => b < a))
    (hmin : ∀ q ∈ p :: tail, 2 ≤ q) :
    tail.length + 2 ≤ p := by
  induction tail generalizing p with
  | nil => simpa using hmin p (by simp)
  | cons q rest ih =>
      have hpair := List.pairwise_cons.mp horder
      have hqLower := ih q hpair.2 (fun a ha => hmin a (by simp [ha]))
      have hqp : q < p := hpair.1 q (by simp)
      simp only [List.length_cons]
      omega

/-- Distinct decreasing integers at least 2 have product at least `(k+1)!`.
This is the finite arithmetic input in the large-rank branch of Theorem 5. -/
theorem iwaniecStrictList_factorial_le_prod
    (ordered : List Nat) (horder : ordered.Pairwise (fun a b => b < a))
    (hmin : ∀ p ∈ ordered, 2 ≤ p) :
    (ordered.length + 1).factorial ≤ ordered.prod := by
  induction ordered with
  | nil => simp
  | cons p tail ih =>
      have hpair := List.pairwise_cons.mp horder
      have htail := ih hpair.2 (fun q hq => hmin q (by simp [hq]))
      have hhead := iwaniecStrictList_head_ge_length p tail horder hmin
      simp only [List.length_cons, List.prod_cons, Nat.factorial_succ]
      exact Nat.mul_le_mul hhead htail

theorem iwaniecCubicRealProductCount_eq_zero_of_factorial
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat)
    (horder : factors.Pairwise (fun a b => b < a))
    (hmin : ∀ p ∈ factors, 2 ≤ p)
    (hfactorial : level ≤ ((k + 1).factorial : Real)) :
    iwaniecCubicRealProductCount offset level factors k = 0 := by
  classical
  unfold iwaniecCubicRealProductCount
  have hempty : ((factors.sublistsLen k).filter fun extension =>
      decide (iwaniecCubicRealAdmissible offset level extension ∧
        (extension.prod : Real) < level)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro extension hext htrue
    have hprodLt := (of_decide_eq_true htrue).2
    obtain ⟨hsub, hlength⟩ := List.mem_sublistsLen.mp hext
    have hprodLower := iwaniecStrictList_factorial_le_prod extension
      (horder.sublist hsub) (fun p hp => hmin p (hsub.subset hp))
    rw [hlength] at hprodLower
    have hprodReal : ((k + 1).factorial : Real) ≤ extension.prod := by
      exact_mod_cast hprodLower
    linarith
  rw [hempty]
  rfl

theorem iwaniecPaperSupportCount_saturated
    {small large : Nat} (hrank : small ≤ large)
    (hparity : Even large ↔ Even small) (level z : Real)
    (hfactorial : level ≤ ((small + 2).factorial : Real)) :
    iwaniecPaperSupportCount large level z =
      iwaniecPaperSupportCount small level z := by
  classical
  unfold iwaniecPaperSupportCount
  simp only [hparity]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hkLarge hkSmall
  have hge : small + 1 ≤ k := by
    simp only [Finset.mem_range] at hkSmall
    omega
  have hfac : ((small + 2).factorial : Real) ≤ ((k + 1).factorial : Real) := by
    exact_mod_cast Nat.factorial_le (show small + 2 ≤ k + 1 by omega)
  apply iwaniecCubicRealProductCount_eq_zero_of_factorial
    _ _ _ k (iwaniecDescendingFactors_strict _) _ (hfactorial.trans hfac)
  intro p hp
  have hpool : p ∈ iwaniecStrictPrimePool z := by
    simpa [iwaniecDescendingFactors] using hp
  exact (mem_iwaniecStrictPrimePool.mp hpool).1.two_le

/-- Increasing the rank by two adds no tuples once the factorial threshold
has exceeded the level; the cutoff parameter remains unchanged. -/
theorem iwaniecPaperA_rank_add_two_saturated
    (rank : Nat) (level s : Real)
    (hfactorial : level ≤ ((rank + 2).factorial : Real)) :
    iwaniecPaperA (rank + 2) level s = iwaniecPaperA rank level s := by
  apply iwaniecPaperSupportCount_saturated (by omega) _ _ _ hfactorial
  simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
  omega

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedPrefixCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Every stop at depth k+1 has a successful length-k prefix. This is
proved on the actual recursive carrier, including the empty-prefix case. -/
theorem iwaniecCubicRealThresholdLayer_zero_of_prefix_count (offset : Nat) (level : Real)
    (factors : List Nat) (k : Nat) (hcount : iwaniecCubicRealCount offset level factors k = 0) :
    iwaniecCubicRealThresholdLayer offset level factors (k + 1) = 0 := by
  induction factors generalizing offset level k with
  | nil => simp
  | cons p tail ih =>
      cases k with
      | zero => simp at hcount
      | succ k =>
          rw [iwaniecCubicRealCount_succ_cons] at hcount
          rw [iwaniecCubicRealThresholdLayer]
          by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
          · rw [if_pos hc] at hcount ⊢
            obtain ⟨hskip, hchild⟩ := Nat.add_eq_zero.mp hcount
            rw [ih offset level (k + 1) hskip, ih (offset + 1) (level / p) k hchild]
            ring
          · rw [if_neg hc] at hcount ⊢
            have hskip : iwaniecCubicRealCount offset level tail (k + 1) = 0 := by simpa using hcount
            rw [ih offset level (k + 1) hskip, if_neg (by omega : k + 1 ≠ 0)]
            ring

theorem iwaniecPaperStoppedLayer_even_zero_of_factorial {level z : Real} (hy : 1 < level)
    (hz : z ≤ level) (k : Nat) (hfactorial : level ≤ ((k + 1).factorial : Real)) :
    iwaniecPaperStoppedLayer 0 level z (k + 1) = 0 := by
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  have hmin : ∀ p ∈ factors, 2 ≤ p := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [factors, iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1.two_le
  have hpos : ∀ p ∈ factors, 0 < p := by intro p hp; have hh := hmin p hp; omega
  have hcutoff : ∀ p ∈ factors, (p : Real) < level := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [factors, iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpPool).2.trans_le hz
  have hzCount := iwaniecCubicRealProductCount_eq_zero_of_factorial 0 level factors k
    (iwaniecDescendingFactors_strict _) hmin hfactorial
  rw [iwaniecCubicRealProductCount_eq_of_cutoff level factors k hy hpos (Finset.pairwise_sort _ _) hcutoff] at hzCount
  exact iwaniecCubicRealThresholdLayer_zero_of_prefix_count 0 level factors k hzCount

theorem iwaniecPaperStoppedLayer_odd_zero_of_factorial {level : Real} (hy : 1 < level)
    (z : Real) (k : Nat) (hfactorial : level ≤ ((k + 1).factorial : Real)) :
    iwaniecPaperStoppedLayer 1 level z (k + 1) = 0 := by
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  have hmin : ∀ p ∈ factors, 2 ≤ p := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [factors, iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1.two_le
  have hpos : ∀ p ∈ factors, 0 < p := by intro p hp; have hh := hmin p hp; omega
  have hzCount := iwaniecCubicRealProductCount_eq_zero_of_factorial 1 level factors k
    (iwaniecDescendingFactors_strict _) hmin hfactorial
  rw [iwaniecCubicRealProductCount_eq_cubicFirst level factors k hy hpos (Finset.pairwise_sort _ _)] at hzCount
  exact iwaniecCubicRealThresholdLayer_zero_of_prefix_count 1 level factors k hzCount

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedPrefixExtension -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecCubicRealCount_successor_zero (offset : Nat) (level : Real) (factors : List Nat) (k : Nat)
    (hcount : iwaniecCubicRealCount offset level factors k = 0) :
    iwaniecCubicRealCount offset level factors (k + 1) = 0 := by
  induction factors generalizing offset level k with
  | nil => simp [iwaniecCubicRealCount]
  | cons p tail ih =>
      cases k with
      | zero => simp at hcount
      | succ k =>
          rw [iwaniecCubicRealCount_succ_cons] at hcount ⊢
          by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
          · rw [if_pos hc] at hcount ⊢
            obtain ⟨hskip, hchild⟩ := Nat.add_eq_zero.mp hcount
            rw [ih offset level (k + 1) hskip, ih (offset + 1) (level / p) k hchild]
          · rw [if_neg hc] at hcount ⊢
            have hskip : iwaniecCubicRealCount offset level tail (k + 1) = 0 := by simpa using hcount
            rw [ih offset level (k + 1) hskip]

/-- The exact shorter prefix used in the source's large-rank argument. -/
theorem iwaniecCubicRealThresholdLayer_zero_after_prefix (offset : Nat) (level : Real)
    (factors : List Nat) (k : Nat) (hcount : iwaniecCubicRealCount offset level factors k = 0) :
    iwaniecCubicRealThresholdLayer offset level factors (k + 2) = 0 :=
  iwaniecCubicRealThresholdLayer_zero_of_prefix_count offset level factors (k + 1)
    (iwaniecCubicRealCount_successor_zero offset level factors k hcount)

theorem iwaniecPaperPrefixCount_zero (offset : Nat) (hoffset : offset = 0 ∨ offset = 1)
    {level z : Real} (hy : 1 < level) (hz : z ≤ level) (k : Nat)
    (hfactorial : level ≤ ((k + 1).factorial : Real)) :
    iwaniecCubicRealCount offset level (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) k = 0 := by
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  have hmin : ∀ p ∈ factors, 2 ≤ p := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [factors, iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1.two_le
  have hpos : ∀ p ∈ factors, 0 < p := by intro p hp; have hh := hmin p hp; omega
  have hcutoff : ∀ p ∈ factors, (p : Real) < level := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [factors, iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpPool).2.trans_le hz
  have hzero := iwaniecCubicRealProductCount_eq_zero_of_factorial offset level factors k
    (iwaniecDescendingFactors_strict _) hmin hfactorial
  rcases hoffset with rfl | rfl
  · rw [iwaniecCubicRealProductCount_eq_of_cutoff level factors k hy hpos (Finset.pairwise_sort _ _) hcutoff] at hzero
    exact hzero
  · rw [iwaniecCubicRealProductCount_eq_cubicFirst level factors k hy hpos (Finset.pairwise_sort _ _)] at hzero
    exact hzero

theorem iwaniecPaperD_add_two_zero_of_factorial (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) (hfactorial : level ≤ ((rank + 1).factorial : Real)) :
    iwaniecPaperD (rank + 2) level s = 0 := by
  let offset := if Even (rank + 2) then 0 else 1
  let t := if Even (rank + 2) then s else max 3 s
  have ht : 1 ≤ t := by dsimp [t]; split; exact hs; exact hs.trans (le_max_right 3 s)
  have ho : offset = 0 ∨ offset = 1 := by dsimp [offset]; split <;> simp
  have hz := iwaniecPaperCutoff_le_level hy ht
  have hc := iwaniecPaperPrefixCount_zero offset ho hy hz rank hfactorial
  exact iwaniecCubicRealThresholdLayer_zero_after_prefix offset level _ rank hc

theorem iwaniecPaperQ_add_two_factorial_saturated (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) (hfactorial : level ≤ ((rank + 1).factorial : Real)) :
    iwaniecPaperQ (rank + 2) level s = iwaniecPaperQ rank level s := by
  have hd := iwaniecPaperD_add_two_zero_of_factorial rank hy hs hfactorial
  by_cases he : Even rank
  · obtain ⟨n, hn⟩ := he
    have hr : rank = 2 * n := by omega
    rw [hr] at hd ⊢
    rw [iwaniecPaperQ_even_succ, hd, add_zero]
  · obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp he
    have hr : rank = 2 * n + 1 := by omega
    rw [hr] at hd ⊢
    rw [iwaniecPaperQ_odd_succ, hd, add_zero]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperARankThreshold -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecFactorial_dominates_level
    {level : Real} (hlevel : 1 < level)
    (hloglog : 4 ≤ Real.log (Real.log level))
    (hsmall : Real.log (Real.log (Real.log level)) ≤
      Real.log (Real.log level) / 4)
    (n : Nat) (hn : 2 * Real.log level / Real.log (Real.log level) ≤ (n : Real)) :
    level ≤ (n.factorial : Real) := by
  let L := Real.log level
  let t := Real.log L
  have hL : 0 < L := Real.log_pos hlevel
  have ht : 0 < t := by dsimp [t, L]; linarith
  have htFour : 4 ≤ t := hloglog
  have hsmall' : Real.log t ≤ t / 4 := hsmall
  have htL : t ≤ L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  let x := 2 * L / t
  have hxPos : 0 < x := div_pos (by positivity) ht
  have hxTwo : 2 ≤ x := by
    apply (le_div_iff₀ ht).2
    nlinarith
  have hxn : x ≤ (n : Real) := hn
  have hnTwo : (2 : Real) ≤ n := hxTwo.trans hxn
  have hnNat : 1 ≤ n := by exact_mod_cast (show (1 : Real) ≤ n by linarith)
  have hnPos : (0 : Real) < n := by linarith
  have hlogx : Real.log x = Real.log 2 + t - Real.log t := by
    dsimp [x, t]
    rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by norm_num) hL.ne']
  have hlogxLower : 3 * t / 4 ≤ Real.log x := by
    rw [hlogx]
    have hlogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hlognLower : t / 2 ≤ Real.log (n : Real) - 1 := by
    have hmono := Real.log_le_log hxPos hxn
    linarith
  have hnProduct : 2 * L ≤ (n : Real) * t := (div_le_iff₀ ht).1 hxn
  have hmain : L ≤ (n : Real) * Real.log (n : Real) - n := by
    have hmul := mul_le_mul_of_nonneg_left hlognLower hnPos.le
    nlinarith
  have hstirling := Erdos696.Mertens.log_factorial_ge n hnNat
  have hlog : Real.log level ≤ Real.log (n.factorial : Real) := hmain.trans hstirling
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (zero_lt_one.trans hlevel),
    Real.exp_log (by exact_mod_cast Nat.factorial_pos n)] at hexp

/-- Uniform large-rank threshold in the source's normalization. -/
theorem eventually_iwaniecFactorial_dominates_level :
    ∀ᶠ level : Real in atTop, ∀ n : Nat,
      2 * Real.log level / Real.log (Real.log level) ≤ (n : Real) →
        level ≤ (n.factorial : Real) := by
  have hloglog : Tendsto (fun level : Real => Real.log (Real.log level))
      atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlogRatio : Tendsto (fun t : Real => Real.log t / t) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall := (hlogRatio.comp hloglog).eventually
    (gt_mem_nhds (show (0 : Real) < 1 / 4 by norm_num))
  filter_upwards [eventually_gt_atTop (1 : Real),
    hloglog.eventually (eventually_ge_atTop (4 : Real)), hsmall] with level hy ht hratio
  intro n hn
  apply iwaniecFactorial_dominates_level hy ht _ n hn
  have htPos : 0 < Real.log (Real.log level) := by linarith
  have hscaled := (div_lt_iff₀ htPos).1 hratio
  linarith

/-- The large-rank branch needs no prime distribution hypothesis: the same
parity count is already saturated beyond `2 log y / log log y`. -/
theorem eventually_iwaniecPaperA_largeRank_saturated :
    ∀ᶠ level : Real in atTop, ∀ rank : Nat, ∀ s : Real,
      2 * Real.log level / Real.log (Real.log level) ≤ (rank + 2 : Nat) →
        iwaniecPaperA (rank + 2) level s = iwaniecPaperA rank level s := by
  filter_upwards [eventually_iwaniecFactorial_dominates_level] with level hlevel
  intro rank s hrank
  exact iwaniecPaperA_rank_add_two_saturated rank level s (hlevel (rank + 2) hrank)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedFactorialShift -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- Stirling with the finite index slack needed for the exact successful
prefixes in the source's large-rank branch. -/
theorem iwaniecFactorial_shifted_dominates_level {level : Real} (hy : 1 < level)
    (htwelve : 12 ≤ Real.log (Real.log level))
    (hsmall : Real.log (Real.log (Real.log level)) ≤ Real.log (Real.log level) / 4)
    (hscale : Real.log (Real.log level) ≤ Real.log level / 6)
    (n : Nat) (hn : 2 * Real.log level / Real.log (Real.log level) ≤ ((n + 3 : Nat) : Real)) :
    level ≤ (n.factorial : Real) := by
  let L := Real.log level
  let t := Real.log L
  have hL : 0 < L := Real.log_pos hy
  have ht : 0 < t := by dsimp [t, L]; linarith
  have ht12 : 12 ≤ t := htwelve
  have hsmall' : Real.log t ≤ t / 4 := hsmall
  have hscale' : t ≤ L / 6 := hscale
  have hn' : 2 * L / t ≤ (n : Real) + 3 := by simpa only [Nat.cast_add, Nat.cast_ofNat] using hn
  have hprod := (div_le_iff₀ ht).mp hn'
  have hnprod : (3 / 2 : Real) * L ≤ (n : Real) * t := by nlinarith only [hprod, hscale']
  have hratio : L / t ≤ (n : Real) := (div_le_iff₀ ht).mpr (by linarith)
  have hnPos : (0 : Real) < n := (div_pos hL ht).trans_le hratio
  have hnNat : 1 ≤ n := by exact_mod_cast hnPos
  have hlogn := Real.log_le_log (div_pos hL ht) hratio
  rw [Real.log_div hL.ne' ht.ne'] at hlogn
  change t - Real.log t ≤ Real.log (n : Real) at hlogn
  have hlognLower : 2 * t / 3 ≤ Real.log (n : Real) - 1 := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hlognLower hnPos.le
  have hmain : L ≤ (n : Real) * Real.log (n : Real) - n := by nlinarith only [hscaled, hnprod]
  have hstirling := Erdos696.Mertens.log_factorial_ge n hnNat
  have hlog : Real.log level ≤ Real.log (n.factorial : Real) := hmain.trans hstirling
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (zero_lt_one.trans hy), Real.exp_log (by exact_mod_cast Nat.factorial_pos n)] at he

theorem eventually_iwaniecFactorial_shifted_dominates_level :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ n : Nat,
      2 * Real.log level / Real.log (Real.log level) ≤ ((n + 3 : Nat) : Real) →
        level ≤ (n.factorial : Real) := by
  have hloglog : Tendsto (fun level : Real => Real.log (Real.log level)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hratio := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hsmall := (hratio.comp hloglog).eventually (Iio_mem_nhds (show (0 : Real) < 1 / 4 by norm_num))
  have hscale := (hratio.comp Real.tendsto_log_atTop).eventually (Iio_mem_nhds (show (0 : Real) < 1 / 6 by norm_num))
  filter_upwards [eventually_gt_atTop (1 : Real), hloglog.eventually_ge_atTop 12, hsmall, hscale]
    with level hy ht hs hc
  have hL : 0 < Real.log level := Real.log_pos hy
  have ht0 : 0 < Real.log (Real.log level) := by linarith
  have hs' : Real.log (Real.log (Real.log level)) ≤ Real.log (Real.log level) / 4 := by
    have hh := (div_lt_iff₀ ht0).mp (show Real.log (Real.log (Real.log level)) / Real.log (Real.log level) < 1 / 4 from hs)
    linarith
  have hc' : Real.log (Real.log level) ≤ Real.log level / 6 := by
    have hh := (div_lt_iff₀ hL).mp (show Real.log (Real.log level) / Real.log level < 1 / 6 from hc)
    linarith
  exact ⟨hy, fun n hn => iwaniecFactorial_shifted_dominates_level hy ht hs' hc' n hn⟩

end

end Erdos1212Kernel
end
