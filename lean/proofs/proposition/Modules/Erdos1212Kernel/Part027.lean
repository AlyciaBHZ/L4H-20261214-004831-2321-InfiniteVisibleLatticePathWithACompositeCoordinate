import Erdos1212Kernel.Part023
import Erdos1212Kernel.Part024
import Erdos1212Kernel.Part026
import Mathlib.Tactic.Positivity

/- Erdos1212Kernel.IwaniecAuxiliaryWeightedFunctions -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecAuxTau (rank : Nat) (level s : Real) : Real :=
  iwaniecAuxWeightPower level s * iwaniecAuxG (rank + 1) s

def iwaniecAuxMu (rank : Nat) (level s : Real) : Real :=
  iwaniecAuxWeightLowerPower level s * iwaniecAuxG (rank + 1) s

def iwaniecAuxWeightedIntegrand (rank : Nat) (level s : Real) : Real :=
  iwaniecAuxWeightLowerPower level s * iwaniecAuxG rank (s - 1) * s / (s - 1) ^ 2

theorem iwaniecAuxWeightedIntegrand_eq (rank : Nat) (level s : Real) :
    iwaniecAuxWeightedIntegrand rank level s =
      iwaniecAuxWeightLowerPower level s * iwaniecAuxGKernel rank s := by
  unfold iwaniecAuxWeightedIntegrand iwaniecAuxGKernel
  ring

theorem iwaniecAuxTau_pos (rank : Nat) (level : Real) {s : Real} (hs : 2 ≤ s) :
    0 < iwaniecAuxTau rank level s :=
  mul_pos (iwaniecAuxWeightPower_pos level (by linarith)) (iwaniecAuxG_pos (rank + 1) hs)

theorem iwaniecAuxMu_pos (rank : Nat) (level : Real) {s : Real} (hs : 2 ≤ s) :
    0 < iwaniecAuxMu rank level s :=
  mul_pos (iwaniecAuxWeightLowerPower_pos level (by linarith)) (iwaniecAuxG_pos (rank + 1) hs)

theorem iwaniecAuxWeightedIntegrand_pos (rank : Nat) (level : Real) {s : Real} (hs : 3 ≤ s) :
    0 < iwaniecAuxWeightedIntegrand rank level s := by
  rw [iwaniecAuxWeightedIntegrand_eq]
  exact mul_pos (iwaniecAuxWeightLowerPower_pos level (by linarith)) (iwaniecAuxGKernel_pos rank hs)

theorem iwaniecAuxTau_hasDerivAt (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : 3 < s) :
    HasDerivAt (iwaniecAuxTau rank level)
      (iwaniecAuxWeightPower level s *
        (iwaniecAuxWeightLogDerivative level s * iwaniecAuxG (rank + 1) s - iwaniecAuxGKernel rank s)) s := by
  have h := (iwaniecAuxWeightPower_hasDerivAt hy (show 1 ≤ s by linarith)).mul
    (iwaniecAuxG_succ_hasDerivAt rank hs)
  convert h using 1 <;> first | rfl | ring

/-- The exact sign from the derivative of the source's tau. The weight
derivative subtracts from the positive G-kernel term in `-tau'`. -/
theorem neg_deriv_iwaniecAuxTau (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : 3 < s) :
    -deriv (iwaniecAuxTau rank level) s =
      iwaniecAuxWeightPower level s *
        (iwaniecAuxGKernel rank s - iwaniecAuxWeightLogDerivative level s * iwaniecAuxG (rank + 1) s) := by
  rw [(iwaniecAuxTau_hasDerivAt rank hy hs).deriv]
  ring

theorem iwaniecAuxMu_eq_tau_div_base (rank : Nat)
    (level : Real) {s : Real} (hs : 1 ≤ s) :
    iwaniecAuxMu rank level s = iwaniecAuxTau rank level s / iwaniecAuxWeightBase level s ^ 5 := by
  unfold iwaniecAuxMu iwaniecAuxTau
  rw [iwaniecAuxWeightPower_split level hs]
  field_simp [(iwaniecAuxWeightBase_pos level hs).ne']

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWeightError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecAuxWeightError (level s : Real) : Real :=
  100 * iwaniecAuxCorollaryConstant * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2

theorem iwaniecAuxWeightLogDerivative_le_forty
    {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) (hlog : 1 ≤ Real.log s) :
    iwaniecAuxWeightLogDerivative level s ≤
      40 * s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2 := by
  have hsPos : 0 < s := by linarith
  have hL : 0 < Real.log level := Real.log_pos hy
  have hlogPos : 0 < Real.log s := by linarith
  have hpow : Real.log s ^ 4 ≤ Real.log s ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hlog (pow_nonneg hlogPos.le 4)
    simpa only [mul_one, ← pow_succ] using h
  have hlogBase := Real.log_le_sub_one_of_pos (iwaniecAuxWeightBase_pos level hs)
  have hden : Real.log level ^ 2 ≤ s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2 := by
    have hnn := mul_nonneg (sq_nonneg s) (pow_nonneg hlogPos.le 5)
    linarith
  have hnum : 0 ≤ 5 * s * (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) := by positivity
  have hpoly : 5 * s * (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) ≤
      35 * s ^ 2 * Real.log s ^ 5 := by
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 25 * s ^ 2 by positivity)
    nlinarith
  have hfrac := (div_le_div_of_nonneg_left hnum (sq_pos_of_pos hL) hden).trans
    (div_le_div_of_nonneg_right hpoly (sq_nonneg (Real.log level)))
  have hlogBase' : Real.log (iwaniecAuxWeightBase level s) ≤
      s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2 := by
    unfold iwaniecAuxWeightBase at hlogBase ⊢
    linarith
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hlogBase' (show (0 : Real) ≤ 5 by norm_num)) hfrac
  unfold iwaniecAuxWeightLogDerivative
  convert hsum using 1 <;> ring

/-- Source's `100*c3*t^2*log^4(t)/log^2(y)` derivative loss, with the
actual G-corollary producer consumed. No xi-size premise is used here. -/
theorem neg_deriv_iwaniecAuxTau_gt_error_bound (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : 3 < s) (hlog : 1 ≤ Real.log s) :
    iwaniecAuxWeightPower level s * iwaniecAuxGKernel rank s * (1 - iwaniecAuxWeightError level s) <
      -deriv (iwaniecAuxTau rank level) s := by
  have hL := Real.log_pos hy
  have hlogPos : 0 < Real.log s := by linarith
  have hD := iwaniecAuxWeightLogDerivative_le_forty hy (show 1 ≤ s by linarith) hlog
  have hG := iwaniecAuxG_log_lt_kernel rank hs
  have hGPos := iwaniecAuxG_pos (rank + 1) (s := s) (by linarith)
  have hKPos := iwaniecAuxGKernel_pos rank hs.le
  have hWPos := iwaniecAuxWeightPower_pos level (s := s) (by linarith)
  have hCPos : 0 < iwaniecAuxCorollaryConstant := by
    linarith [iwaniecAuxCorollaryConstant_gt_three_hundred]
  have hscale : 0 < 100 * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2 := by positivity
  have hDhundred : iwaniecAuxWeightLogDerivative level s ≤
      (100 * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2) * Real.log s := by
    have hnn : 0 ≤ s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2 := by positivity
    have h40 : 40 * s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2 ≤
        (100 * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2) * Real.log s := by
      calc
        _ = 40 * (s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2) := by ring
        _ ≤ 100 * (s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num : (40 : Real) ≤ 100) hnn
        _ = _ := by ring
    exact hD.trans h40
  have hprod := mul_le_mul_of_nonneg_right hDhundred hGPos.le
  have hsmall := mul_lt_mul_of_pos_left hG hscale
  have hloss : iwaniecAuxWeightLogDerivative level s * iwaniecAuxG (rank + 1) s <
      iwaniecAuxWeightError level s * iwaniecAuxGKernel rank s := by
    calc
      _ ≤ (100 * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2) * Real.log s *
          iwaniecAuxG (rank + 1) s := hprod
      _ = (100 * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2) *
          (iwaniecAuxG (rank + 1) s * Real.log s) := by ring
      _ < (100 * s ^ 2 * Real.log s ^ 4 / Real.log level ^ 2) *
          (iwaniecAuxCorollaryConstant * iwaniecAuxGKernel rank s) := hsmall
      _ = _ := by unfold iwaniecAuxWeightError; ring
  rw [neg_deriv_iwaniecAuxTau rank hy hs]
  have hdiff : iwaniecAuxGKernel rank s * (1 - iwaniecAuxWeightError level s) <
      iwaniecAuxGKernel rank s - iwaniecAuxWeightLogDerivative level s * iwaniecAuxG (rank + 1) s := by
    nlinarith
  have h := mul_lt_mul_of_pos_left hdiff hWPos
  simpa only [mul_assoc] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWeightAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecWeight_error_lt_one {C z v : Real} (hC : 0 < C) (hz : 0 < z) (hv : 1 ≤ v)
    (hscale : z * v ^ (22 / 5 : Real) ≤ 1) (hlarge : 120 * C < v ^ (2 / 5 : Real)) :
    100 * C * z * v ^ 4 < 1 := by
  have hvPos : 0 < v := by linarith
  have hp : v ^ 4 * v ^ (2 / 5 : Real) = v ^ (22 / 5 : Real) := by
    rw [← Real.rpow_natCast v 4, ← Real.rpow_add hvPos]
    norm_num
  have hprod : (100 * C * z * v ^ 4) * v ^ (2 / 5 : Real) ≤ 100 * C := by
    calc
      _ = 100 * C * (z * (v ^ 4 * v ^ (2 / 5 : Real))) := by ring
      _ = 100 * C * (z * v ^ (22 / 5 : Real)) := by rw [hp]
      _ ≤ _ := by nlinarith
  have hpowPos := Real.rpow_pos_of_pos hvPos (2 / 5 : Real)
  by_contra hnot
  have hge : 1 ≤ 100 * C * z * v ^ 4 := le_of_not_gt hnot
  nlinarith

/-- The exact `23/5`, `2/5`, and `600*C` scalar line in the source's
proof of (3.16). -/
theorem iwaniecWeight_source_expansion_lower
    {C z v : Real} (hC : 0 < C) (hz : 0 < z) (hv : 1 ≤ v)
    (hscale : z * v ^ (22 / 5 : Real) ≤ 1) :
    1 + (5 * v ^ (2 / 5 : Real) - 600 * C) * z * v ^ (23 / 5 : Real) ≤
      (1 + 5 * z * v ^ 5) * (1 - 100 * C * z * v ^ 4) := by
  have hvPos : 0 < v := by linarith
  have hpow5 : v ^ (2 / 5 : Real) * v ^ (23 / 5 : Real) = v ^ 5 := by
    rw [← Real.rpow_add hvPos]
    norm_num
  have hpow9 : v ^ (22 / 5 : Real) * v ^ (23 / 5 : Real) = v ^ 9 := by
    rw [← Real.rpow_add hvPos]
    norm_num
  have hpow4 : v ^ 4 ≤ v ^ (23 / 5 : Real) := by
    have h := Real.rpow_le_rpow_of_exponent_le hv (show (4 : Real) ≤ 23 / 5 by norm_num)
    norm_num at h
    exact h
  have hsmall : 100 * C * z * v ^ 4 ≤ 100 * C * z * v ^ (23 / 5 : Real) :=
    mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hcross : z ^ 2 * v ^ 9 ≤ z * v ^ (23 / 5 : Real) := by
    have h := mul_le_mul_of_nonneg_right hscale (show 0 ≤ z * v ^ (23 / 5 : Real) by positivity)
    have heq : (z * v ^ (22 / 5 : Real)) * (z * v ^ (23 / 5 : Real)) = z ^ 2 * v ^ 9 := by
      calc
        _ = z ^ 2 * (v ^ (22 / 5 : Real) * v ^ (23 / 5 : Real)) := by ring
        _ = _ := by rw [hpow9]
    rw [heq, one_mul] at h
    exact h
  have hcrossScaled := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 500 * C by positivity)
  calc
    _ = 1 + 5 * z * v ^ 5 - 100 * C * z * v ^ (23 / 5 : Real) -
        500 * C * z * v ^ (23 / 5 : Real) := by rw [← hpow5]; ring
    _ ≤ 1 + 5 * z * v ^ 5 - 100 * C * z * v ^ 4 - 500 * C * z ^ 2 * v ^ 9 := by
      nlinarith
    _ = _ := by ring

theorem iwaniecWeight_bernoulli_five {a : Real} (ha : 0 ≤ a) :
    1 + 5 * a ≤ (1 + a) ^ 5 := by
  have h : 0 ≤ a ^ 2 * (10 + 10 * a + 5 * a ^ 2 + a ^ 3) := by positivity
  nlinarith

theorem iwaniecWeight_absorbs_error {C z v : Real} (hC : 0 < C) (hz : 0 < z) (hv : 1 ≤ v)
    (hscale : z * v ^ (22 / 5 : Real) ≤ 1) (hlarge : 120 * C < v ^ (2 / 5 : Real)) :
    1 < (1 + z * v ^ 5) ^ 5 * (1 - 100 * C * z * v ^ 4) := by
  have herror := iwaniecWeight_error_lt_one hC hz hv hscale hlarge
  have hsource := iwaniecWeight_source_expansion_lower hC hz hv hscale
  have hbern := iwaniecWeight_bernoulli_five (show 0 ≤ z * v ^ 5 by positivity)
  have hpos : 0 < (5 * v ^ (2 / 5 : Real) - 600 * C) * z * v ^ (23 / 5 : Real) := by
    have hcoef : 0 < 5 * v ^ (2 / 5 : Real) - 600 * C := by linarith
    exact mul_pos (mul_pos hcoef hz) (Real.rpow_pos_of_pos (by linarith : 0 < v) _)
  have hmult := mul_le_mul_of_nonneg_right hbern (show 0 ≤ 1 - 100 * C * z * v ^ 4 by linarith)
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryXiWeightScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecAuxSZero_log_ge_one {s : Real} (hs : iwaniecAuxSZero < s) : 1 ≤ Real.log s := by
  have hC := iwaniecAuxCorollaryConstant_gt_three_hundred
  have hb : 1 ≤ 120 * iwaniecAuxCorollaryConstant := by linarith
  have hp := Real.self_le_rpow_of_one_le hb (by norm_num : (1 : Real) ≤ 5 / 2)
  have hlog := iwaniecAuxSZero_log_threshold hs
  linarith

/-- Source xi-scale inequality, including the finite-level side condition:
`s>s0` and `s<=xi(y)` imply all its needed logarithms have the right sign. -/
theorem iwaniecAuxRange_log_power_scale
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    s ^ 2 * Real.log s ^ (22 / 5 : Real) ≤ Real.log level ^ 2 := by
  let u := Real.log (Real.log (3 * level))
  have hu : 0 < u := by
    have h := iwaniecAuxRange_loglog_gt_one hy hs hxi
    dsimp [u]
    linarith
  have hsPos : 0 < s := by linarith [iwaniecAuxSZero_large]
  have hv := iwaniecAuxSZero_log_ge_one hs
  have hvu := iwaniecAuxRange_log_le_shiftedLogLog hy hs hxi
  have hp := Real.rpow_le_rpow (show 0 ≤ Real.log s by linarith) hvu
    (show (0 : Real) ≤ 22 / 5 by norm_num)
  have hpow : 0 < u ^ (11 / 5 : Real) := Real.rpow_pos_of_pos hu _
  have hxi' : s ≤ Real.log level / u ^ (11 / 5 : Real) := hxi
  have hprod := (le_div_iff₀ hpow).mp hxi'
  have hprodNonneg : 0 ≤ s * u ^ (11 / 5 : Real) := mul_nonneg hsPos.le hpow.le
  have hsq := pow_le_pow_left₀ hprodNonneg hprod 2
  have hpowSq : (u ^ (11 / 5 : Real)) ^ 2 = u ^ (22 / 5 : Real) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]
    norm_num
  rw [mul_pow, hpowSq] at hsq
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg s)).trans hsq

theorem iwaniecAuxRange_normalized_scale
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    (s ^ 2 / Real.log level ^ 2) * Real.log s ^ (22 / 5 : Real) ≤ 1 := by
  have h := iwaniecAuxRange_log_power_scale hy hs hxi
  rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos (Real.log_pos hy))]
  exact h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWeightedDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecAuxRange_error_lt_one
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    iwaniecAuxWeightError level s < 1 := by
  have hC : 0 < iwaniecAuxCorollaryConstant := by linarith [iwaniecAuxCorollaryConstant_gt_three_hundred]
  have hsPos : 0 < s := by linarith [iwaniecAuxSZero_large]
  have hz : 0 < s ^ 2 / Real.log level ^ 2 := div_pos (sq_pos_of_pos hsPos) (sq_pos_of_pos (Real.log_pos hy))
  have h := iwaniecWeight_error_lt_one hC hz (iwaniecAuxSZero_log_ge_one hs)
    (iwaniecAuxRange_normalized_scale hy hs hxi) (iwaniecAuxSZero_log_two_fifths hs)
  unfold iwaniecAuxWeightError
  convert h using 1 <;> ring

theorem iwaniecAuxRange_weight_absorption
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    1 < iwaniecAuxWeightBase level s ^ 5 * (1 - iwaniecAuxWeightError level s) := by
  have hC : 0 < iwaniecAuxCorollaryConstant := by linarith [iwaniecAuxCorollaryConstant_gt_three_hundred]
  have hsPos : 0 < s := by linarith [iwaniecAuxSZero_large]
  have hz : 0 < s ^ 2 / Real.log level ^ 2 := div_pos (sq_pos_of_pos hsPos) (sq_pos_of_pos (Real.log_pos hy))
  have h := iwaniecWeight_absorbs_error hC hz (iwaniecAuxSZero_log_ge_one hs)
    (iwaniecAuxRange_normalized_scale hy hs hxi) (iwaniecAuxSZero_log_two_fifths hs)
  unfold iwaniecAuxWeightBase iwaniecAuxWeightError
  convert h using 1 <;> ring

/-- Source (3.16), now with its actual s0 and xi conditions supplying
every logarithm, power, and error-absorption input. -/
theorem iwaniecAuxWeightedIntegrand_lt_neg_tau_deriv (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    iwaniecAuxWeightedIntegrand rank level s < -deriv (iwaniecAuxTau rank level) s := by
  have hsThree : 3 < s := by linarith [iwaniecAuxSZero_large]
  have hraw := neg_deriv_iwaniecAuxTau_gt_error_bound rank hy hsThree (iwaniecAuxSZero_log_ge_one hs)
  have habsorb := iwaniecAuxRange_weight_absorption hy hs hxi
  have hpos : 0 < iwaniecAuxWeightLowerPower level s * iwaniecAuxGKernel rank s :=
    mul_pos (iwaniecAuxWeightLowerPower_pos level (by linarith)) (iwaniecAuxGKernel_pos rank hsThree.le)
  have hscaled := mul_lt_mul_of_pos_left habsorb hpos
  have hmiddle : iwaniecAuxWeightedIntegrand rank level s <
      iwaniecAuxWeightPower level s * iwaniecAuxGKernel rank s * (1 - iwaniecAuxWeightError level s) := by
    rw [iwaniecAuxWeightedIntegrand_eq, iwaniecAuxWeightPower_split level (show 1 ≤ s by linarith)]
    convert hscaled using 1 <;> ring
  exact hmiddle.trans hraw

theorem iwaniecAuxTau_deriv_neg (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    deriv (iwaniecAuxTau rank level) s < 0 := by
  have h := iwaniecAuxWeightedIntegrand_lt_neg_tau_deriv rank hy hs hxi
  have hp := iwaniecAuxWeightedIntegrand_pos rank level (s := s) (by linarith [iwaniecAuxSZero_large])
  linarith

theorem iwaniecAuxTau_strictAntiOn (rank : Nat) {level : Real} (hy : 1 < level) :
    StrictAntiOn (iwaniecAuxTau rank level) (Set.Ioo iwaniecAuxSZero (iwaniecPaperXi level)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro s hs
    exact (iwaniecAuxTau_hasDerivAt rank hy (by linarith [hs.1, iwaniecAuxSZero_large])).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : s ∈ Set.Ioo iwaniecAuxSZero (iwaniecPaperXi level) := interior_subset hs
    exact iwaniecAuxTau_deriv_neg rank hy hs'.1 hs'.2.le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLowerPowerDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecAuxLowerPowerLogDerivative (level s : Real) : Real :=
  5 * Real.log (iwaniecAuxWeightBase level s) +
    5 * (s - 1) * (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) /
      (s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2)

theorem iwaniecAuxWeightLowerPower_hasDerivAt
    {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) :
    HasDerivAt (iwaniecAuxWeightLowerPower level)
      (iwaniecAuxWeightLowerPower level s * iwaniecAuxLowerPowerLogDerivative level s) s := by
  have hbase := iwaniecAuxWeightBase_hasDerivAt level (show 0 < s by linarith)
  have hexp : HasDerivAt (fun t : Real => 5 * (t - 1)) 5 s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const 1).const_mul 5
  have hraw := hbase.rpow hexp (iwaniecAuxWeightBase_pos level hs)
  refine hraw.congr_deriv ?_
  rw [Real.rpow_sub_one (iwaniecAuxWeightBase_pos level hs).ne']
  have hid := iwaniecAuxWeightBase_logDerivative_identity hy hs
  unfold iwaniecAuxWeightLowerPower iwaniecAuxLowerPowerLogDerivative
  calc
    _ = iwaniecAuxWeightBase level s ^ (5 * (s - 1)) *
        (5 * Real.log (iwaniecAuxWeightBase level s) + 5 * (s - 1) *
          (((2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) / Real.log level ^ 2) /
            iwaniecAuxWeightBase level s)) := by ring
    _ = _ := by rw [hid]; ring

theorem iwaniecAuxLowerPowerLogDerivative_le_full
    {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) :
    iwaniecAuxLowerPowerLogDerivative level s ≤ iwaniecAuxWeightLogDerivative level s := by
  have hlog := Real.log_nonneg hs
  have hs0 : 0 ≤ s := by linarith
  have hnum : 0 ≤ 5 * (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) := by positivity
  have hden : 0 ≤ s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2 := by positivity
  have hnonneg := div_nonneg hnum hden
  calc
    _ = iwaniecAuxWeightLogDerivative level s -
        5 * (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) /
          (s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2) := by
      unfold iwaniecAuxLowerPowerLogDerivative iwaniecAuxWeightLogDerivative
      ring
    _ ≤ _ := sub_le_self _ hnonneg

theorem iwaniec_log_le_two_log_pred {s : Real} (hs : 3 ≤ s) :
    Real.log s ≤ 2 * Real.log (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hsq : s ≤ (s - 1) ^ 2 := by nlinarith [sq_nonneg (s - 3)]
  have hh := Real.log_le_log hs0 hsq
  simpa only [Real.log_pow, Nat.cast_ofNat] using hh

/-- The original derivative-loss estimate, at the literal shifted G
argument occurring in Corollary 3. No shifted weight is substituted. -/
theorem iwaniecAuxLowerPower_shifted_loss_lt
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s)
    (hxi : s ≤ iwaniecPaperXi level) :
    iwaniecAuxCorollaryConstant * iwaniecAuxLowerPowerLogDerivative level s < Real.log (s - 1) := by
  have hC : 0 < iwaniecAuxCorollaryConstant := by linarith [iwaniecAuxCorollaryConstant_gt_three_hundred]
  have hs3 : 3 ≤ s := by linarith [iwaniecAuxSZero_large]
  have hlog : 1 ≤ Real.log s := iwaniecAuxSZero_log_ge_one hs
  have hlog0 : 0 < Real.log s := by linarith
  have hlow := iwaniecAuxLowerPowerLogDerivative_le_full hy (show 1 ≤ s by linarith)
  have hfull := iwaniecAuxWeightLogDerivative_le_forty hy (show 1 ≤ s by linarith) hlog
  have herror := iwaniecAuxRange_error_lt_one hy hs hxi
  have hlogpred := iwaniec_log_le_two_log_pred hs3
  calc
    _ ≤ iwaniecAuxCorollaryConstant * (40 * s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2) :=
      mul_le_mul_of_nonneg_left (hlow.trans hfull) hC.le
    _ = ((2 / 5 : Real) * Real.log s) * iwaniecAuxWeightError level s := by
      unfold iwaniecAuxWeightError
      ring
    _ < ((2 / 5 : Real) * Real.log s) * 1 :=
      mul_lt_mul_of_pos_left herror (by positivity)
    _ ≤ Real.log (s - 1) := by linarith only [hlogpred, hlog0]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeProfile -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecCorollaryThreeProfile (rank : Nat) (level s : Real) : Real :=
  iwaniecAuxWeightLowerPower level s * iwaniecAuxG rank (s - 1)

theorem iwaniecAuxG_add_two (rank : Nat) (s : Real) :
    iwaniecAuxG (rank + 2) s = iwaniecAuxG rank s := by
  simp [iwaniecAuxG, Nat.even_add]

theorem iwaniecAuxG_hasDerivAt_same_rank (rank : Nat) {s : Real} (hs : 3 < s) :
    HasDerivAt (iwaniecAuxG rank) (-iwaniecAuxGKernel (rank + 1) s) s := by
  have hh := iwaniecAuxG_succ_hasDerivAt (rank + 1) hs
  have heq : iwaniecAuxG ((rank + 1) + 1) = iwaniecAuxG rank := by
    funext t
    simpa only [Nat.add_assoc] using iwaniecAuxG_add_two rank t
  rwa [heq] at hh

theorem iwaniecCorollaryThreeProfile_pos (rank : Nat) (level : Real) {s : Real} (hs : 3 ≤ s) :
    0 < iwaniecCorollaryThreeProfile rank level s :=
  mul_pos (iwaniecAuxWeightLowerPower_pos level (by linarith))
    (iwaniecAuxG_pos rank (by linarith))

theorem iwaniecCorollaryThreeProfile_hasDerivAt (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : 4 < s) :
    HasDerivAt (iwaniecCorollaryThreeProfile rank level)
      (iwaniecAuxWeightLowerPower level s *
        (iwaniecAuxLowerPowerLogDerivative level s * iwaniecAuxG rank (s - 1) -
          iwaniecAuxGKernel (rank + 1) (s - 1))) s := by
  have hshift := (iwaniecAuxG_hasDerivAt_same_rank rank (show 3 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hh := (iwaniecAuxWeightLowerPower_hasDerivAt hy (show 1 ≤ s by linarith)).mul hshift
  unfold iwaniecCorollaryThreeProfile
  convert hh using 1
  <;> first | (funext t; rfl) | (simp only [Function.comp_def, id_eq, Pi.mul_apply, mul_one]; ring)

theorem iwaniecCorollaryThreeProfile_deriv_neg (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s)
    (hxi : s ≤ iwaniecPaperXi level) :
    deriv (iwaniecCorollaryThreeProfile rank level) s < 0 := by
  have hs4 : 4 < s := by linarith [iwaniecAuxSZero_large]
  have hC : 0 < iwaniecAuxCorollaryConstant := by linarith [iwaniecAuxCorollaryConstant_gt_three_hundred]
  have hG : 0 < iwaniecAuxG rank (s - 1) := iwaniecAuxG_pos rank (by linarith)
  have hD := mul_lt_mul_of_pos_right (iwaniecAuxLowerPower_shifted_loss_lt hy hs hxi) hG
  have hHazard := iwaniecAuxG_log_lt_kernel (rank + 1) (s := s - 1) (by linarith)
  rw [show (rank + 1) + 1 = rank + 2 by omega, iwaniecAuxG_add_two] at hHazard
  have hprod : iwaniecAuxCorollaryConstant *
      (iwaniecAuxLowerPowerLogDerivative level s * iwaniecAuxG rank (s - 1)) <
      iwaniecAuxCorollaryConstant * iwaniecAuxGKernel (rank + 1) (s - 1) := by
    have hh := hD.trans (by simpa only [mul_comm] using hHazard)
    simpa only [mul_assoc] using hh
  have hnegative : iwaniecAuxLowerPowerLogDerivative level s * iwaniecAuxG rank (s - 1) <
      iwaniecAuxGKernel (rank + 1) (s - 1) := by
    nlinarith only [hprod, hC]
  rw [(iwaniecCorollaryThreeProfile_hasDerivAt rank hy hs4).deriv]
  exact mul_neg_of_pos_of_neg (iwaniecAuxWeightLowerPower_pos level (by linarith))
    (sub_neg.mpr hnegative)

theorem iwaniecCorollaryThreeProfile_antitoneOn (rank : Nat) {level : Real} (hy : 1 < level) :
    AntitoneOn (iwaniecCorollaryThreeProfile rank level)
      (Set.Icc iwaniecAuxSZero (iwaniecPaperXi level)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro s hs
    exact (iwaniecCorollaryThreeProfile_hasDerivAt rank hy
      (by linarith [hs.1, iwaniecAuxSZero_large])).continuousAt.continuousWithinAt
  · intro s hs
    have hs' := interior_subset hs
    exact (iwaniecCorollaryThreeProfile_hasDerivAt rank hy
      (by linarith [hs'.1, iwaniecAuxSZero_large])).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (iwaniecCorollaryThreeProfile_deriv_neg rank hy hs.1 hs.2.le).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal weight displayed in the proof of Corollary 3. -/
def iwaniecCorollaryThreePrimeWeight (rank : Nat) (level x : Real) : Real :=
  (1 + Real.log (Real.log level / Real.log x) ^ 5 / Real.log x ^ 2) ^
      (5 * (Real.log level / Real.log x - 1)) *
    iwaniecAuxG rank (Real.log level / Real.log x - 1) / Real.log (level / x) ^ 2

def iwaniecCorollaryThreeScaledProfile (rank : Nat) (level s : Real) : Real :=
  iwaniecCorollaryThreeProfile rank level s * (s / (s - 1)) ^ 2

theorem iwaniecCorollaryThreePrimeWeight_literal_normalization (rank : Nat)
    {level x : Real} (hy : 1 < level) (hx : 1 < x) :
    iwaniecCorollaryThreePrimeWeight rank level x =
      iwaniecCorollaryThreeProfile rank level (Real.log level / Real.log x) /
        (Real.log level - Real.log x) ^ 2 := by
  have hL : Real.log level ≠ 0 := (Real.log_pos hy).ne'
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hbase : 1 + Real.log (Real.log level / Real.log x) ^ 5 / Real.log x ^ 2 =
      iwaniecAuxWeightBase level (Real.log level / Real.log x) := by
    unfold iwaniecAuxWeightBase
    field_simp [hL, hl]
    <;> ring
  unfold iwaniecCorollaryThreePrimeWeight iwaniecCorollaryThreeProfile iwaniecAuxWeightLowerPower
  rw [hbase, Real.log_div (by linarith : level ≠ 0) (by linarith : x ≠ 0)]

theorem iwaniecCorollaryThreePrimeWeight_scaled_normalization (rank : Nat)
    {level x : Real} (hy : 1 < level) (hx : 1 < x) (hxy : x < level) :
    iwaniecCorollaryThreePrimeWeight rank level x =
      iwaniecCorollaryThreeScaledProfile rank level (Real.log level / Real.log x) /
        Real.log level ^ 2 := by
  rw [iwaniecCorollaryThreePrimeWeight_literal_normalization rank hy hx]
  unfold iwaniecCorollaryThreeScaledProfile
  have hL : Real.log level ≠ 0 := (Real.log_pos hy).ne'
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hdiff : Real.log level - Real.log x ≠ 0 :=
    (sub_pos.mpr (Real.log_lt_log (by linarith) hxy)).ne'
  field_simp [hL, hl, hdiff]
  <;> ring

theorem iwaniecCorollaryThreePrimeWeight_at_scale (rank : Nat)
    {level t : Real} (hy : 1 < level) (ht : 1 < t) :
    iwaniecCorollaryThreePrimeWeight rank level (iwaniecExpReciprocalScale (Real.log level) t) =
      iwaniecCorollaryThreeScaledProfile rank level t / Real.log level ^ 2 := by
  have hL := Real.log_pos hy
  have hx : 1 < iwaniecExpReciprocalScale (Real.log level) t :=
    Real.one_lt_exp_iff.mpr (div_pos hL (by linarith))
  have hxy : iwaniecExpReciprocalScale (Real.log level) t < level := by
    calc
      _ < Real.exp (Real.log level) := Real.exp_lt_exp.mpr (div_lt_self hL ht)
      _ = _ := Real.exp_log (by linarith)
  rw [iwaniecCorollaryThreePrimeWeight_scaled_normalization rank hy hx hxy]
  have heq : Real.log level / Real.log (iwaniecExpReciprocalScale (Real.log level) t) = t := by
    unfold iwaniecExpReciprocalScale
    rw [Real.log_exp]
    field_simp [hL.ne', (show t ≠ 0 by linarith)]
  rw [heq]

theorem iwaniec_squared_reciprocal_ratio_antitone :
    AntitoneOn (fun t : Real => (t / (t - 1)) ^ 2) (Set.Ici (2 : Real)) := by
  intro x hx y hy hxy
  have hx1 : 0 < x - 1 := by linarith [hx.out]
  have hy1 : 0 < y - 1 := by linarith [hy.out]
  have hratio : y / (y - 1) ≤ x / (x - 1) := by
    apply (div_le_div_iff₀ hy1 hx1).mpr
    nlinarith only [hxy]
  exact pow_le_pow_left₀ (div_nonneg (by linarith [hy.out]) hy1.le) hratio 2

theorem iwaniecCorollaryThreeScaledProfile_antitoneOn (rank : Nat)
    {level : Real} (hy : 1 < level) :
    AntitoneOn (iwaniecCorollaryThreeScaledProfile rank level)
      (Set.Icc iwaniecAuxSZero (iwaniecPaperXi level)) := by
  intro x hx y hyy hxy
  have hx3 : 3 ≤ x := by linarith [hx.1, iwaniecAuxSZero_large]
  have hy3 : 3 ≤ y := hx3.trans hxy
  have hprofile := iwaniecCorollaryThreeProfile_antitoneOn rank hy hx hyy hxy
  have hratio := iwaniec_squared_reciprocal_ratio_antitone
    (show (2 : Real) ≤ x by linarith only [hx3]) (show (2 : Real) ≤ y by linarith only [hy3]) hxy
  exact mul_le_mul hprofile hratio (sq_nonneg _) (iwaniecCorollaryThreeProfile_pos rank level hx3).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeMonotonicity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecReciprocalLog_coordinate_mem
    {level s T x : Real} (hy : 1 < level) (hs : 1 < s) (hsT : s ≤ T)
    (hx : x ∈ Set.Icc (iwaniecExpReciprocalScale (Real.log level) T)
      (iwaniecExpReciprocalScale (Real.log level) s)) :
    1 < x ∧ x < level ∧ Real.log level / Real.log x ∈ Set.Icc s T := by
  have hL : 0 < Real.log level := Real.log_pos hy
  have hT : 0 < T := by linarith
  have hs0 : 0 < s := by linarith
  have hleft : 1 < iwaniecExpReciprocalScale (Real.log level) T :=
    Real.one_lt_exp_iff.mpr (div_pos hL hT)
  have hx1 : 1 < x := hleft.trans_le hx.1
  have hx0 : 0 < x := by linarith
  have hright : iwaniecExpReciprocalScale (Real.log level) s < level := by
    calc
      _ < Real.exp (Real.log level) := Real.exp_lt_exp.mpr (div_lt_self hL hs)
      _ = _ := Real.exp_log (by linarith)
  have hxlevel : x < level := hx.2.trans_lt hright
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hloglo := Real.log_le_log (Real.exp_pos (Real.log level / T)) hx.1
  have hloghi := Real.log_le_log hx0 hx.2
  simp only [iwaniecExpReciprocalScale, Real.log_exp] at hloglo hloghi
  have htlow : s ≤ Real.log level / Real.log x := by
    apply (le_div_iff₀ hl).mpr
    have hh := (le_div_iff₀ hs0).mp hloghi
    linarith only [hh]
  have hthigh : Real.log level / Real.log x ≤ T := by
    apply (div_le_iff₀ hl).mpr
    have hh := (div_le_iff₀ hT).mp hloglo
    linarith only [hh]
  exact ⟨hx1, hxlevel, htlow, hthigh⟩

theorem iwaniecCorollaryThreeScaledProfile_pos (rank : Nat) (level : Real)
    {s : Real} (hs : 3 ≤ s) : 0 < iwaniecCorollaryThreeScaledProfile rank level s := by
  have hratio : 0 < s / (s - 1) := div_pos (by linarith) (by linarith)
  exact mul_pos (iwaniecCorollaryThreeProfile_pos rank level hs) (pow_pos hratio 2)

theorem iwaniecCorollaryThreePrimeWeight_monotoneOn (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero ≤ s) (hsxi : s ≤ iwaniecPaperXi level) :
    MonotoneOn (iwaniecCorollaryThreePrimeWeight rank level)
      (Set.Icc (iwaniecExpReciprocalScale (Real.log level) (iwaniecPaperXi level))
        (iwaniecExpReciprocalScale (Real.log level) s)) := by
  have hs1 : 1 < s := by linarith [iwaniecAuxSZero_large]
  intro x hx z hz hxz
  obtain ⟨hx1, hxlevel, hxt⟩ := iwaniecReciprocalLog_coordinate_mem hy hs1 hsxi hx
  obtain ⟨hz1, hzlevel, hzt⟩ := iwaniecReciprocalLog_coordinate_mem hy hs1 hsxi hz
  have htx : Real.log level / Real.log x ∈ Set.Icc iwaniecAuxSZero (iwaniecPaperXi level) :=
    ⟨hs.trans hxt.1, hxt.2⟩
  have htz : Real.log level / Real.log z ∈ Set.Icc iwaniecAuxSZero (iwaniecPaperXi level) :=
    ⟨hs.trans hzt.1, hzt.2⟩
  have horder : Real.log level / Real.log z ≤ Real.log level / Real.log x :=
    div_le_div_of_nonneg_left (Real.log_pos hy).le (Real.log_pos hx1)
      (Real.log_le_log (by linarith) hxz)
  have hprofile := iwaniecCorollaryThreeScaledProfile_antitoneOn rank hy htz htx horder
  rw [iwaniecCorollaryThreePrimeWeight_scaled_normalization rank hy hx1 hxlevel,
    iwaniecCorollaryThreePrimeWeight_scaled_normalization rank hy hz1 hzlevel]
  exact div_le_div_of_nonneg_right hprofile (sq_nonneg (Real.log level))

theorem iwaniecCorollaryThreePrimeWeight_pos_on (rank : Nat)
    {level s x : Real} (hy : 1 < level) (hs : iwaniecAuxSZero ≤ s) (hsxi : s ≤ iwaniecPaperXi level)
    (hx : x ∈ Set.Icc (iwaniecExpReciprocalScale (Real.log level) (iwaniecPaperXi level))
      (iwaniecExpReciprocalScale (Real.log level) s)) :
    0 < iwaniecCorollaryThreePrimeWeight rank level x := by
  have hs1 : 1 < s := by linarith [iwaniecAuxSZero_large]
  obtain ⟨hx1, hxlevel, hxt⟩ := iwaniecReciprocalLog_coordinate_mem hy hs1 hsxi hx
  have ht3 : 3 ≤ Real.log level / Real.log x := by linarith [hxt.1, iwaniecAuxSZero_large]
  rw [iwaniecCorollaryThreePrimeWeight_scaled_normalization rank hy hx1 hxlevel]
  exact div_pos (iwaniecCorollaryThreeScaledProfile_pos rank level ht3)
    (sq_pos_of_pos (Real.log_pos hy))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeIntegral -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem iwaniec_integral_expReciprocal_change (g : Real → Real)
    {L s T : Real} (hL : 0 < L) (hs : 1 < s) (hsT : s ≤ T) :
    (∫ x in (iwaniecExpReciprocalScale L T)..(iwaniecExpReciprocalScale L s), g x) =
      ∫ t in T..s, g (iwaniecExpReciprocalScale L t) * (-Real.exp (L / t) * L / t ^ 2) := by
  let scale := iwaniecExpReciprocalScale L
  let scaleDeriv := fun t : Real => -Real.exp (L / t) * L / t ^ 2
  have hd : ∀ t ∈ Set.uIcc T s, HasDerivAt scale (scaleDeriv t) t := by
    intro t ht
    rw [Set.uIcc_comm, Set.uIcc_of_le hsT] at ht
    exact iwaniecExpReciprocalScale_hasDerivAt (by linarith [ht.1])
  have hc : ContinuousOn scale (Set.uIcc T s) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hnonpos : ∀ t ∈ Set.Ioo (min T s) (max T s), scaleDeriv t ≤ 0 := by
    intro t _ht
    dsimp [scaleDeriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hL.le) (sq_nonneg t)
  have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := T) (b := s) (g := g)
    hc (fun t ht => hd t (by
      rw [Set.uIcc_comm, Set.uIcc_of_le hsT]
      rw [min_eq_right hsT, max_eq_left hsT] at ht
      exact ⟨ht.1.le, ht.2.le⟩)) hnonpos
  exact hh.symm

theorem iwaniecCorollaryThree_integrand_transform (rank : Nat)
    {level t : Real} (hy : 1 < level) (ht : 1 < t) :
    (iwaniecCorollaryThreePrimeWeight rank level
      (iwaniecExpReciprocalScale (Real.log level) t) /
      (iwaniecExpReciprocalScale (Real.log level) t *
        Real.log (iwaniecExpReciprocalScale (Real.log level) t))) *
      (-Real.exp (Real.log level / t) * Real.log level / t ^ 2) =
      -(iwaniecAuxWeightedIntegrand rank level t / Real.log level ^ 2) := by
  rw [iwaniecCorollaryThreePrimeWeight_at_scale rank hy ht]
  unfold iwaniecExpReciprocalScale iwaniecCorollaryThreeScaledProfile
    iwaniecCorollaryThreeProfile iwaniecAuxWeightedIntegrand
  rw [Real.log_exp]
  have hL : Real.log level ≠ 0 := (Real.log_pos hy).ne'
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have he : Real.exp (Real.log level / t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hL, ht0, ht1, he]
  <;> ring

theorem iwaniecCorollaryThree_integral (rank : Nat)
    {level s T : Real} (hy : 1 < level) (hs : 1 < s) (hsT : s ≤ T) :
    (∫ x in (iwaniecExpReciprocalScale (Real.log level) T)..
      (iwaniecExpReciprocalScale (Real.log level) s),
      iwaniecCorollaryThreePrimeWeight rank level x / (x * Real.log x)) =
      (Real.log level ^ 2)⁻¹ * ∫ t in s..T, iwaniecAuxWeightedIntegrand rank level t := by
  rw [iwaniec_integral_expReciprocal_change _ (Real.log_pos hy) hs hsT]
  have hpoint : (∫ t in T..s,
      iwaniecCorollaryThreePrimeWeight rank level (iwaniecExpReciprocalScale (Real.log level) t) /
        (iwaniecExpReciprocalScale (Real.log level) t *
          Real.log (iwaniecExpReciprocalScale (Real.log level) t)) *
        (-Real.exp (Real.log level / t) * Real.log level / t ^ 2)) =
        ∫ t in T..s, -(Real.log level ^ 2)⁻¹ * iwaniecAuxWeightedIntegrand rank level t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_comm, Set.uIcc_of_le hsT] at ht
    dsimp only
    rw [iwaniecCorollaryThree_integrand_transform rank hy (hs.trans_le ht.1)]
    ring
  rw [hpoint, intervalIntegral.integral_const_mul, intervalIntegral.integral_symm]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWeightedRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecAuxWeightBase_monotoneOn (level : Real) :
    MonotoneOn (iwaniecAuxWeightBase level) (Set.Ici (1 : Real)) := by
  intro x hx y hy hxy
  have hxPos : 0 < x := by linarith [hx.out]
  have hlog := Real.log_le_log hxPos hxy
  have hp := pow_le_pow_left₀ (Real.log_nonneg hx) hlog 5
  have hsq := pow_le_pow_left₀ hxPos.le hxy 2
  have hprod := mul_le_mul hsq hp (pow_nonneg (Real.log_nonneg hx) 5) (sq_nonneg y)
  have hdiv := div_le_div_of_nonneg_right hprod (sq_nonneg (Real.log level))
  unfold iwaniecAuxWeightBase
  simpa only [add_comm] using add_le_add_left hdiv 1

theorem iwaniecAuxWeightLowerPower_continuousAt (level : Real) {s : Real} (hs : 1 ≤ s) :
    ContinuousAt (iwaniecAuxWeightLowerPower level) s := by
  have hbase := iwaniecAuxWeightBase_hasDerivAt level (show 0 < s by linarith)
  have hexp : HasDerivAt (fun t : Real => 5 * (t - 1)) 5 s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const 1).const_mul 5
  exact (hbase.rpow hexp (iwaniecAuxWeightBase_pos level hs)).continuousAt

theorem iwaniecAuxWeightedIntegrand_continuousOn (rank : Nat) (level : Real) :
    ContinuousOn (iwaniecAuxWeightedIntegrand rank level) (Set.Ioi (3 : Real)) := by
  have hc : ContinuousOn (iwaniecAuxWeightLowerPower level) (Set.Ioi (3 : Real)) := by
    intro s hs
    exact (iwaniecAuxWeightLowerPower_continuousAt level (by linarith [hs.out])).continuousWithinAt
  apply (hc.mul (iwaniecAuxGKernel_continuousOn rank)).congr
  intro s _hs
  exact iwaniecAuxWeightedIntegrand_eq rank level s

theorem iwaniecAuxTau_continuousOn (rank : Nat) {level : Real} (hy : 1 < level) :
    ContinuousOn (iwaniecAuxTau rank level) (Set.Ioi (3 : Real)) := by
  intro s hs
  exact (iwaniecAuxTau_hasDerivAt rank hy hs).continuousAt.continuousWithinAt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryLemmaEleven -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- Source (3.15). The positive value of tau at xi is retained in the
FTC bound before dropping it to obtain the stated strict inequality. -/
theorem iwaniecAuxLemmaEleven (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s < iwaniecPaperXi level) :
    (∫ t in s..(iwaniecPaperXi level), iwaniecAuxWeightedIntegrand rank level t) <
      iwaniecAuxTau rank level s := by
  have hsThree : 3 < s := by linarith [iwaniecAuxSZero_large]
  have hsubset : Set.Icc s (iwaniecPaperXi level) ⊆ Set.Ioi (3 : Real) := by
    intro t ht
    exact hsThree.trans_le ht.1
  have hcont := (iwaniecAuxTau_continuousOn rank hy).mono hsubset
  have hint : IntegrableOn (iwaniecAuxWeightedIntegrand rank level) (Set.Icc s (iwaniecPaperXi level)) :=
    ((iwaniecAuxWeightedIntegrand_continuousOn rank level).mono hsubset).integrableOn_Icc
  let slope := fun t : Real => -(iwaniecAuxWeightPower level t *
    (iwaniecAuxWeightLogDerivative level t * iwaniecAuxG (rank + 1) t - iwaniecAuxGKernel rank t))
  have hd : ∀ t ∈ Set.Ioo s (iwaniecPaperXi level),
      HasDerivWithinAt (fun t => -iwaniecAuxTau rank level t) (slope t) (Set.Ioi t) t := by
    intro t ht
    exact (iwaniecAuxTau_hasDerivAt rank hy (hsThree.trans ht.1)).neg.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ioo s (iwaniecPaperXi level), iwaniecAuxWeightedIntegrand rank level t ≤ slope t := by
    intro t ht
    have h := iwaniecAuxWeightedIntegrand_lt_neg_tau_deriv rank hy (hs.trans ht.1) ht.2.le
    rw [(iwaniecAuxTau_hasDerivAt rank hy (hsThree.trans ht.1)).deriv] at h
    exact h.le
  have hFTC := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hxi.le hcont.neg hd hint hbound
  have htopPos := iwaniecAuxTau_pos rank level (s := iwaniecPaperXi level) (by linarith)
  simp only [Pi.neg_apply] at hFTC
  linarith

theorem iwaniecAuxLemmaEleven_explicit (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s < iwaniecPaperXi level) :
    (∫ t in s..(iwaniecPaperXi level),
      (1 + t ^ 2 * Real.log t ^ 5 / Real.log level ^ 2) ^ (5 * (t - 1)) *
        iwaniecAuxG rank (t - 1) * t / (t - 1) ^ 2) <
      (1 + s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2) ^ (5 * s) * iwaniecAuxG (rank + 1) s := by
  exact iwaniecAuxLemmaEleven rank hy hs hxi

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeEndpoint -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem iwaniecAuxG_shift_le_eight_square (rank : Nat) {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxG rank (s - 1) ≤ 8 * s ^ 2 * iwaniecAuxG (rank + 1) s := by
  have hup := (iwaniecAuxG_bounds rank (s := s - 1) (by linarith)).2
  have hlo := (iwaniecAuxG_bounds (rank + 1) (s := s) (by linarith)).1
  have hlag := iwaniecAuxM_lag_lt_four_square hs
  have hscaled := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 8 * s ^ 2 by positivity)
  nlinarith only [hup, hlag, hscaled]

theorem iwaniecCorollaryThreeScaledProfile_endpoint_bound (rank : Nat)
    (level : Real) {s : Real} (hs : 3 ≤ s) :
    iwaniecCorollaryThreeScaledProfile rank level s ≤ 20 * s ^ 2 * iwaniecAuxTau rank level s := by
  have hlowpos := (iwaniecAuxWeightLowerPower_pos level (s := s) (by linarith)).le
  have hfullpos := (iwaniecAuxWeightPower_pos level (s := s) (by linarith)).le
  have hGpos := (iwaniecAuxG_pos rank (s := s - 1) (by linarith)).le
  have hGnext := (iwaniecAuxG_pos (rank + 1) (s := s) (by linarith)).le
  have hbase := iwaniecAuxWeightBase_one_le level (s := s) (by linarith)
  have hbasepow : 1 ≤ iwaniecAuxWeightBase level s ^ 5 := one_le_pow₀ hbase
  have hW : iwaniecAuxWeightLowerPower level s ≤ iwaniecAuxWeightPower level s := by
    rw [iwaniecAuxWeightPower_split level (show 1 ≤ s by linarith)]
    nlinarith only [hbasepow, hlowpos]
  have hG := iwaniecAuxG_shift_le_eight_square rank hs
  have hratio : s / (s - 1) ≤ 3 / 2 := by
    apply (div_le_iff₀ (show 0 < s - 1 by linarith)).mpr
    linarith only [hs]
  have hratio0 : 0 ≤ s / (s - 1) := div_nonneg (by linarith) (by linarith)
  have hratioSq : (s / (s - 1)) ^ 2 ≤ 9 / 4 := by
    have hh := pow_le_pow_left₀ hratio0 hratio 2
    norm_num at hh
    exact hh
  have hproduct := mul_le_mul hG hratioSq (sq_nonneg _) (by positivity : 0 ≤ 8 * s ^ 2 * iwaniecAuxG (rank + 1) s)
  calc
    _ = iwaniecAuxWeightLowerPower level s *
        (iwaniecAuxG rank (s - 1) * (s / (s - 1)) ^ 2) := by
      unfold iwaniecCorollaryThreeScaledProfile iwaniecCorollaryThreeProfile
      ring
    _ ≤ iwaniecAuxWeightLowerPower level s *
        ((8 * s ^ 2 * iwaniecAuxG (rank + 1) s) * (9 / 4)) :=
      mul_le_mul_of_nonneg_left hproduct hlowpos
    _ ≤ iwaniecAuxWeightPower level s * ((8 * s ^ 2 * iwaniecAuxG (rank + 1) s) * (9 / 4)) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    _ = 18 * s ^ 2 * iwaniecAuxTau rank level s := by unfold iwaniecAuxTau; ring
    _ ≤ _ := by
      have hp : 0 ≤ s ^ 2 * iwaniecAuxTau rank level s :=
        mul_nonneg (sq_nonneg s) (iwaniecAuxTau_pos rank level (by linarith)).le
      nlinarith only [hp]

theorem iwaniecAuxLemmaEleven_closed (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero ≤ s) (hxi : s ≤ iwaniecPaperXi level) :
    (∫ t in s..(iwaniecPaperXi level), iwaniecAuxWeightedIntegrand rank level t) <
      iwaniecAuxTau rank level s := by
  have hs3 : 3 < s := by linarith [iwaniecAuxSZero_large]
  by_cases heq : s = iwaniecPaperXi level
  · rw [← heq, intervalIntegral.integral_same]
    exact iwaniecAuxTau_pos rank level (by linarith)
  · have hstrict : s < iwaniecPaperXi level := lt_of_le_of_ne hxi heq
    have hsubset : Set.Icc s (iwaniecPaperXi level) ⊆ Set.Ioi (3 : Real) :=
      fun t ht => hs3.trans_le ht.1
    have hc := (iwaniecAuxTau_continuousOn rank hy).mono hsubset
    have hi : IntegrableOn (iwaniecAuxWeightedIntegrand rank level)
        (Set.Icc s (iwaniecPaperXi level)) volume :=
      ((iwaniecAuxWeightedIntegrand_continuousOn rank level).mono hsubset).integrableOn_Icc
    let slope := fun t : Real => -(iwaniecAuxWeightPower level t *
      (iwaniecAuxWeightLogDerivative level t * iwaniecAuxG (rank + 1) t - iwaniecAuxGKernel rank t))
    have hd : ∀ t ∈ Set.Ioo s (iwaniecPaperXi level),
        HasDerivWithinAt (fun t => -iwaniecAuxTau rank level t) (slope t) (Set.Ioi t) t := by
      intro t ht
      exact (iwaniecAuxTau_hasDerivAt rank hy (hs3.trans ht.1)).neg.hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ioo s (iwaniecPaperXi level), iwaniecAuxWeightedIntegrand rank level t ≤ slope t := by
      intro t ht
      have hh := iwaniecAuxWeightedIntegrand_lt_neg_tau_deriv rank hy (hs.trans_lt ht.1) ht.2.le
      rw [(iwaniecAuxTau_hasDerivAt rank hy (hs3.trans ht.1)).deriv] at hh
      exact hh.le
    have hFTC := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hstrict.le hc.neg hd hi hbound
    have hpos := iwaniecAuxTau_pos rank level (s := iwaniecPaperXi level) (by linarith)
    simp only [Pi.neg_apply] at hFTC
    linarith

theorem iwaniecCorollaryThree_left_cutoff_two
    {level : Real} (hy : 1 < level) (hxi : iwaniecAuxSZero ≤ iwaniecPaperXi level) :
    2 ≤ iwaniecExpReciprocalScale (Real.log level) (iwaniecPaperXi level) := by
  have hu : 1 < Real.log (Real.log (3 * level)) := by
    by_contra hn
    have hh := iwaniecPaperXi_le_small_when_loglog_small hy (le_of_not_gt hn)
    linarith [iwaniecAuxSZero_large]
  have hL : 0 < Real.log level := Real.log_pos hy
  have hpow : 0 < Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) := by positivity
  have hquot : Real.log level / iwaniecPaperXi level =
      Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) := by
    unfold iwaniecPaperXi
    field_simp [hL.ne', hpow.ne']
  have hone : 1 ≤ Real.log level / iwaniecPaperXi level := by
    rw [hquot]
    exact Real.one_le_rpow hu.le (by norm_num)
  exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hone)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeHigh -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


def iwaniecCorollaryThreePrimeSum (rank : Nat) (level s : Real) : Real :=
  iwaniecPrimeReciprocalWeightedRealInterval (iwaniecCorollaryThreePrimeWeight rank level)
    (iwaniecExpReciprocalScale (Real.log level) (iwaniecPaperXi level))
    (iwaniecExpReciprocalScale (Real.log level) s)

/-- The source's first case of Corollary 3, with its literal weight,
finite prime interval, and effective factor, including both endpoints. -/
theorem exists_iwaniecCorollaryThree_high_constant :
    ∃ C : Real, 0 < C ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ s → s ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreePrimeSum rank level s ≤
        (iwaniecAuxTau rank level s / Real.log level ^ 2) *
          (1 + 20 * C * iwaniecPaperXi level ^ 2 *
            Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level))) := by
  obtain ⟨C, hC, hsource⟩ := exists_iwaniecLemma13_real_constant
  refine ⟨C, hC, ?_⟩
  intro rank level s hy hs hxi
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let B := iwaniecExpReciprocalScale L ξ
  let A := iwaniecExpReciprocalScale L s
  let b := iwaniecCorollaryThreePrimeWeight rank level
  let J := ∫ x in B..A, b x / (x * Real.log x)
  let T := iwaniecAuxTau rank level s / L ^ 2
  let E := Real.exp (-Real.sqrt (L / ξ))
  have hL : 0 < L := Real.log_pos hy
  have hs3 : 3 ≤ s := by linarith [iwaniecAuxSZero_large]
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < ξ := hs0.trans_le hxi
  have hB : 2 ≤ B := iwaniecCorollaryThree_left_cutoff_two hy (hs.trans hxi)
  have hBA : B ≤ A := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hs0 hxi)
  have hmono := iwaniecCorollaryThreePrimeWeight_monotoneOn rank hy hs hxi
  have hnonneg : ∀ x ∈ Set.Icc B A, 0 ≤ b x :=
    fun x hx => (iwaniecCorollaryThreePrimeWeight_pos_on rank hy hs hxi hx).le
  have herr := hsource b B A hB hBA hmono hnonneg
  have herr' : |iwaniecCorollaryThreePrimeSum rank level s - J| ≤ C * b A * E := by
    simpa only [iwaniecCorollaryThreePrimeSum, J, A, B, L, ξ, b, E,
      iwaniecExpReciprocalScale, Real.log_exp] using herr
  have hint : J < T := by
    have hh := mul_lt_mul_of_pos_left (iwaniecAuxLemmaEleven_closed rank hy hs hxi)
      (inv_pos.mpr (sq_pos_of_pos hL))
    dsimp [J, B, A, b]
    rw [iwaniecCorollaryThree_integral rank hy (show 1 < s by linarith) hxi]
    simpa only [T, L, div_eq_mul_inv, mul_comm] using hh
  have hTau : 0 ≤ iwaniecAuxTau rank level s := (iwaniecAuxTau_pos rank level (by linarith)).le
  have hsquare : s ^ 2 ≤ ξ ^ 2 := by nlinarith only [hs0, hxi]
  have hbA : b A ≤ 20 * ξ ^ 2 * T := by
    dsimp [b, A]
    rw [iwaniecCorollaryThreePrimeWeight_at_scale rank hy (show 1 < s by linarith)]
    calc
      _ ≤ (20 * s ^ 2 * iwaniecAuxTau rank level s) / L ^ 2 :=
        div_le_div_of_nonneg_right (iwaniecCorollaryThreeScaledProfile_endpoint_bound rank level hs3)
          (sq_nonneg L)
      _ ≤ (20 * ξ ^ 2 * iwaniecAuxTau rank level s) / L ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (by norm_num)) hTau)
          (sq_nonneg L)
      _ = _ := by dsimp [T]; ring
  have hbudget : C * b A * E ≤ T * (20 * C * ξ ^ 2 * E) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbA hC.le)
      (show 0 ≤ E from (Real.exp_pos (-Real.sqrt (L / ξ))).le)
    convert hh using 1 <;> ring
  have habs := (le_abs_self (iwaniecCorollaryThreePrimeSum rank level s - J)).trans herr'
  change iwaniecCorollaryThreePrimeSum rank level s ≤ T * (1 + 20 * C * ξ ^ 2 * E)
  calc
    _ ≤ J + C * b A * E := by linarith only [habs]
    _ ≤ T + T * (20 * C * ξ ^ 2 * E) := add_le_add hint.le hbudget
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeDomain -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The actual shifted-G domain: 3 in the even case and 2 in the odd
case. This is not identified with the different lower range in the scan. -/
def iwaniecCorollaryThreeDomainStart (rank : Nat) : Real := iwaniecAuxGStart rank + 1

theorem iwaniecCorollaryThreeDomainStart_bounds (rank : Nat) :
    2 ≤ iwaniecCorollaryThreeDomainStart rank ∧ iwaniecCorollaryThreeDomainStart rank ≤ 3 := by
  unfold iwaniecCorollaryThreeDomainStart iwaniecAuxGStart
  split_ifs <;> norm_num

theorem iwaniecCorollaryThreeDomainStart_eq (rank : Nat) :
    iwaniecCorollaryThreeDomainStart rank = (5 + (-1 : Real) ^ rank) / 2 := by
  rw [neg_one_pow_eq_ite]
  unfold iwaniecCorollaryThreeDomainStart iwaniecAuxGStart
  split_ifs <;> norm_num

theorem iwaniecCorollaryThreeDomainStart_eq_tail (rank : Nat) :
    iwaniecCorollaryThreeDomainStart rank = iwaniecAuxGTailStart (rank + 1) := by
  unfold iwaniecCorollaryThreeDomainStart iwaniecAuxGStart iwaniecAuxGTailStart
  by_cases hr : Even rank <;> simp [Nat.even_add_one, hr] <;> norm_num

theorem iwaniecAuxG_shift_le_eight_square_exactDomain (rank : Nat)
    {s : Real} (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    iwaniecAuxG rank (s - 1) ≤ 8 * s ^ 2 * iwaniecAuxG (rank + 1) s := by
  by_cases hs3 : 3 ≤ s
  · exact iwaniecAuxG_shift_le_eight_square rank hs3
  · have hs2 : 2 ≤ s := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
    have hr : ¬Even rank := by
      intro hr
      have hh := hs
      simp only [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, if_pos hr] at hh
      linarith
    have hshift : iwaniecAuxG rank (s - 1) = 1 := by
      rw [iwaniecAuxG, if_neg hr, iwaniecAuxUpper_initial (by linarith)]
    have hnext : iwaniecAuxG (rank + 1) s = iwaniecAuxLower s := by
      simp only [iwaniecAuxG, Nat.even_add_one, hr, not_false_eq_true, if_true]
    have hhalf : (1 / 2 : Real) ≤ iwaniecAuxG (rank + 1) s := by
      rw [hnext, iwaniecAuxLower_initial (le_of_not_ge hs3)]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < s - 1 by linarith)
      have hinv := one_div_le_one_div_of_le (show 0 < s - 1 by linarith) (show s - 1 ≤ 2 by linarith)
      linarith
    have hh := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 8 * s ^ 2 by positivity)
    rw [hshift]
    nlinarith only [hh, hs2]

theorem iwaniecAuxG_squared_profile_bound (rank : Nat)
    {s : Real} (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    iwaniecAuxG rank (s - 1) * (s / (s - 1)) ^ 2 ≤
      32 * s ^ 2 * iwaniecAuxG (rank + 1) s := by
  have hs2 : 2 ≤ s := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hratio : s / (s - 1) ≤ 2 := by
    apply (div_le_iff₀ (show 0 < s - 1 by linarith)).mpr
    linarith only [hs2]
  have hratio0 : 0 ≤ s / (s - 1) := div_nonneg (by linarith) (by linarith)
  have hsq : (s / (s - 1)) ^ 2 ≤ 4 := by
    have hh := pow_le_pow_left₀ hratio0 hratio 2
    norm_num at hh
    exact hh
  have hGnext := (iwaniecAuxG_pos (rank + 1) hs2).le
  have hh := mul_le_mul (iwaniecAuxG_shift_le_eight_square_exactDomain rank hs) hsq
    (sq_nonneg _) (by positivity : 0 ≤ 8 * s ^ 2 * iwaniecAuxG (rank + 1) s)
  nlinarith only [hh]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxPrimeSquaredWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The unweighted auxiliary prime weight used in the small-s part of
the printed proof, still at the literal real level y. -/
def iwaniecAuxPrimeSquaredWeight (rank : Nat) (level x : Real) : Real :=
  iwaniecAuxG rank (Real.log level / Real.log x - 1) / Real.log (level / x) ^ 2

theorem iwaniecAuxPrimeSquaredWeight_normalized (rank : Nat)
    {level x : Real} (hy : 1 < level) (hx : 1 < x) :
    iwaniecAuxPrimeSquaredWeight rank level x =
      iwaniecAuxG rank (Real.log level / Real.log x - 1) / (Real.log level - Real.log x) ^ 2 := by
  unfold iwaniecAuxPrimeSquaredWeight
  rw [Real.log_div (by linarith : level ≠ 0) (by linarith : x ≠ 0)]

theorem iwaniecAuxPrimeSquaredWeight_at_scale (rank : Nat)
    {level t : Real} (hy : 1 < level) (ht : 1 < t) :
    iwaniecAuxPrimeSquaredWeight rank level (iwaniecExpReciprocalScale (Real.log level) t) =
      (iwaniecAuxG rank (t - 1) * (t / (t - 1)) ^ 2) / Real.log level ^ 2 := by
  have hL := Real.log_pos hy
  have hx : 1 < iwaniecExpReciprocalScale (Real.log level) t :=
    Real.one_lt_exp_iff.mpr (div_pos hL (by linarith))
  rw [iwaniecAuxPrimeSquaredWeight_normalized rank hy hx]
  unfold iwaniecExpReciprocalScale
  rw [Real.log_exp]
  have hquot : Real.log level / (Real.log level / t) = t := by
    field_simp [hL.ne', (show t ≠ 0 by linarith)]
  rw [hquot]
  field_simp [hL.ne', (show t ≠ 0 by linarith), (show t - 1 ≠ 0 by linarith)]
  <;> ring

theorem iwaniecAuxPrimeSquaredWeight_pos_on (rank : Nat)
    {level s T x : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s)
    (hsT : s ≤ T) (hx : x ∈ Set.Icc (iwaniecExpReciprocalScale (Real.log level) T)
      (iwaniecExpReciprocalScale (Real.log level) s)) :
    0 < iwaniecAuxPrimeSquaredWeight rank level x := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  obtain ⟨hx1, hxy, htx⟩ := iwaniecReciprocalLog_coordinate_mem hy (by linarith) hsT hx
  have harg : iwaniecAuxGStart rank ≤ Real.log level / Real.log x - 1 := by
    unfold iwaniecCorollaryThreeDomainStart at hs
    linarith only [hs, htx.1]
  have hden : 0 < Real.log level - Real.log x := sub_pos.mpr (Real.log_lt_log (by linarith) hxy)
  rw [iwaniecAuxPrimeSquaredWeight_normalized rank hy hx1]
  exact div_pos (iwaniecAuxG_pos_exactDomain rank harg) (sq_pos_of_pos hden)

theorem iwaniecAuxPrimeSquaredWeight_monotoneOn (rank : Nat)
    {level s T : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) (hsT : s ≤ T) :
    MonotoneOn (iwaniecAuxPrimeSquaredWeight rank level)
      (Set.Icc (iwaniecExpReciprocalScale (Real.log level) T)
        (iwaniecExpReciprocalScale (Real.log level) s)) := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  intro x hx z hz hxz
  obtain ⟨hx1, hxlevel, hxt⟩ := iwaniecReciprocalLog_coordinate_mem hy (by linarith) hsT hx
  obtain ⟨hz1, hzlevel, hzt⟩ := iwaniecReciprocalLog_coordinate_mem hy (by linarith) hsT hz
  have hxarg : iwaniecAuxGStart rank ≤ Real.log level / Real.log x - 1 := by
    unfold iwaniecCorollaryThreeDomainStart at hs
    linarith only [hs, hxt.1]
  have hzarg : iwaniecAuxGStart rank ≤ Real.log level / Real.log z - 1 := by
    unfold iwaniecCorollaryThreeDomainStart at hs
    linarith only [hs, hzt.1]
  have hlog := Real.log_le_log (by linarith : 0 < x) hxz
  have htorder := div_le_div_of_nonneg_left (Real.log_pos hy).le (Real.log_pos hx1) hlog
  have hG := iwaniecAuxG_antitoneOn_exactDomain rank hzarg hxarg (by linarith only [htorder])
  have hdenx : 0 < Real.log level - Real.log x := sub_pos.mpr (Real.log_lt_log (by linarith) hxlevel)
  have hdenz : 0 < Real.log level - Real.log z := sub_pos.mpr (Real.log_lt_log (by linarith) hzlevel)
  have hsquare := pow_le_pow_left₀ hdenz.le (sub_le_sub_left hlog (Real.log level)) 2
  rw [iwaniecAuxPrimeSquaredWeight_normalized rank hy hx1, iwaniecAuxPrimeSquaredWeight_normalized rank hy hz1]
  exact (div_le_div_of_nonneg_right hG (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (iwaniecAuxG_pos_exactDomain rank hzarg).le (sq_pos_of_pos hdenz) hsquare)

theorem iwaniecAuxPrimeSquaredWeight_endpoint_bound (rank : Nat)
    {level s : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    iwaniecAuxPrimeSquaredWeight rank level (iwaniecExpReciprocalScale (Real.log level) s) ≤
      32 * s ^ 2 * iwaniecAuxG (rank + 1) s / Real.log level ^ 2 := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  rw [iwaniecAuxPrimeSquaredWeight_at_scale rank hy (by linarith)]
  exact div_le_div_of_nonneg_right (iwaniecAuxG_squared_profile_bound rank hs) (sq_nonneg _)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxPrimeSquaredIntegral -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem iwaniecAuxPrimeSquared_integrand_transform (rank : Nat)
    {level t : Real} (hy : 1 < level) (ht : 1 < t) :
    (iwaniecAuxPrimeSquaredWeight rank level (iwaniecExpReciprocalScale (Real.log level) t) /
      (iwaniecExpReciprocalScale (Real.log level) t *
        Real.log (iwaniecExpReciprocalScale (Real.log level) t))) *
      (-Real.exp (Real.log level / t) * Real.log level / t ^ 2) =
      -(iwaniecAuxGKernel rank t / Real.log level ^ 2) := by
  rw [iwaniecAuxPrimeSquaredWeight_at_scale rank hy ht]
  unfold iwaniecExpReciprocalScale iwaniecAuxGKernel
  rw [Real.log_exp]
  have hL : Real.log level ≠ 0 := (Real.log_pos hy).ne'
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have he : Real.exp (Real.log level / t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hL, ht0, ht1, he]
  <;> ring

theorem iwaniecAuxPrimeSquared_integral_transform (rank : Nat)
    {level s T : Real} (hy : 1 < level) (hs : 1 < s) (hsT : s ≤ T) :
    (∫ x in (iwaniecExpReciprocalScale (Real.log level) T)..
      (iwaniecExpReciprocalScale (Real.log level) s),
      iwaniecAuxPrimeSquaredWeight rank level x / (x * Real.log x)) =
      (Real.log level ^ 2)⁻¹ * ∫ t in s..T, iwaniecAuxGKernel rank t := by
  rw [iwaniec_integral_expReciprocal_change _ (Real.log_pos hy) hs hsT]
  have hpoint : (∫ t in T..s,
      iwaniecAuxPrimeSquaredWeight rank level (iwaniecExpReciprocalScale (Real.log level) t) /
        (iwaniecExpReciprocalScale (Real.log level) t *
          Real.log (iwaniecExpReciprocalScale (Real.log level) t)) *
        (-Real.exp (Real.log level / t) * Real.log level / t ^ 2)) =
        ∫ t in T..s, -(Real.log level ^ 2)⁻¹ * iwaniecAuxGKernel rank t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_comm, Set.uIcc_of_le hsT] at ht
    dsimp only
    rw [iwaniecAuxPrimeSquared_integrand_transform rank hy (hs.trans_le ht.1)]
    ring
  rw [hpoint, intervalIntegral.integral_const_mul, intervalIntegral.integral_symm]
  ring

theorem iwaniecAuxGKernel_finite_integral (rank : Nat)
    {s T : Real} (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) (hsT : s ≤ T) :
    (∫ t in s..T, iwaniecAuxGKernel rank t) =
      iwaniecAuxG (rank + 1) s - iwaniecAuxG (rank + 1) T := by
  have hsTail : iwaniecAuxGTailStart (rank + 1) ≤ s := by
    rwa [← iwaniecCorollaryThreeDomainStart_eq_tail]
  have hfun : (fun t : Real => iwaniecAuxG ((rank + 1) + 1) (t - 1) * t / (t - 1) ^ 2) =
      iwaniecAuxGKernel rank := by
    funext t
    rw [show (rank + 1) + 1 = rank + 2 by omega, iwaniecAuxG_add_two]
    rfl
  have hstart := iwaniecAuxG_tail (rank + 1) hsTail
  have hend := iwaniecAuxG_tail (rank + 1) (hsTail.trans hsT)
  have hi := iwaniecAuxG_tail_integrable (rank + 1) hsTail
  rw [hfun] at hstart hend hi
  have hh := intervalIntegral.integral_Ioi_sub_Ioi hi hsT
  rw [← hstart, ← hend] at hh
  exact hh.symm

theorem iwaniecAuxPrimeSquared_integral_finite (rank : Nat)
    {level s T : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) (hsT : s ≤ T) :
    (∫ x in (iwaniecExpReciprocalScale (Real.log level) T)..
      (iwaniecExpReciprocalScale (Real.log level) s),
      iwaniecAuxPrimeSquaredWeight rank level x / (x * Real.log x)) =
      (iwaniecAuxG (rank + 1) s - iwaniecAuxG (rank + 1) T) / Real.log level ^ 2 := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  rw [iwaniecAuxPrimeSquared_integral_transform rank hy (by linarith) hsT,
    iwaniecAuxGKernel_finite_integral rank hs hsT]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeLow -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem exists_iwaniecCorollaryThree_low_constant :
    ∃ C : Real, 0 < C ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecAuxSZero →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecPrimeReciprocalWeightedRealInterval (iwaniecAuxPrimeSquaredWeight rank level)
        (iwaniecExpReciprocalScale (Real.log level) iwaniecAuxSZero)
        (iwaniecExpReciprocalScale (Real.log level) s) ≤
      (iwaniecAuxG (rank + 1) s - iwaniecAuxG (rank + 1) iwaniecAuxSZero) / Real.log level ^ 2 +
        32 * C * iwaniecPaperXi level ^ 2 * (iwaniecAuxG (rank + 1) s / Real.log level ^ 2) *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)) := by
  obtain ⟨C, hC, hsource⟩ := exists_iwaniecLemma13_real_constant
  refine ⟨C, hC, ?_⟩
  intro rank level s hy hs hs0 hξ
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let B := iwaniecExpReciprocalScale L iwaniecAuxSZero
  let A := iwaniecExpReciprocalScale L s
  let b := iwaniecAuxPrimeSquaredWeight rank level
  let J := ∫ x in B..A, b x / (x * Real.log x)
  let E₀ := Real.exp (-Real.sqrt (L / iwaniecAuxSZero))
  let E := Real.exp (-Real.sqrt (L / ξ))
  have hL : 0 < L := Real.log_pos hy
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hs0pos : 0 < iwaniecAuxSZero := by linarith [iwaniecAuxSZero_large]
  have hspos : 0 < s := by linarith
  have hξpos : 0 < ξ := hs0pos.trans_le hξ
  have hB : 2 ≤ B := (iwaniecCorollaryThree_left_cutoff_two hy hξ).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hs0pos hξ))
  have hBA : B ≤ A := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hspos hs0)
  have hmono := iwaniecAuxPrimeSquaredWeight_monotoneOn rank hy hs hs0
  have hnonneg : ∀ x ∈ Set.Icc B A, 0 ≤ b x :=
    fun x hx => (iwaniecAuxPrimeSquaredWeight_pos_on rank hy hs hs0 hx).le
  have herr := hsource b B A hB hBA hmono hnonneg
  have herr' : |iwaniecPrimeReciprocalWeightedRealInterval b B A - J| ≤ C * b A * E₀ := by
    simpa only [J, b, B, A, E₀, iwaniecExpReciprocalScale, Real.log_exp] using herr
  have hmain : J = (iwaniecAuxG (rank + 1) s - iwaniecAuxG (rank + 1) iwaniecAuxSZero) / L ^ 2 :=
    iwaniecAuxPrimeSquared_integral_finite rank hy hs hs0
  have hG : 0 < iwaniecAuxG (rank + 1) s := iwaniecAuxG_pos (rank + 1) hs2
  have hsquare : s ^ 2 ≤ ξ ^ 2 := by nlinarith only [hspos, hs0, hξ]
  have hbA : b A ≤ 32 * ξ ^ 2 * iwaniecAuxG (rank + 1) s / L ^ 2 := by
    have hh := iwaniecAuxPrimeSquaredWeight_endpoint_bound rank hy hs
    exact hh.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (by norm_num)) hG.le) (sq_nonneg L))
  have hE : E₀ ≤ E := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL.le hs0pos hξ))
  have hbudget : C * b A * E₀ ≤ 32 * C * ξ ^ 2 * (iwaniecAuxG (rank + 1) s / L ^ 2) * E := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hbA hC.le) hE
      (show 0 ≤ E₀ from (Real.exp_pos _).le)
      (show 0 ≤ C * (32 * ξ ^ 2 * iwaniecAuxG (rank + 1) s / L ^ 2) by positivity)
    convert hh using 1 <;> ring
  have habs := (le_abs_self (iwaniecPrimeReciprocalWeightedRealInterval b B A - J)).trans herr'
  have hsum : iwaniecPrimeReciprocalWeightedRealInterval b B A ≤ J + C * b A * E₀ := by
    linarith only [habs]
  exact hsum.trans (by rw [hmain]; exact add_le_add le_rfl hbudget)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeSmallWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecAuxWeightLowerPower_le_upper_at (level : Real)
    {s T : Real} (hs : 1 ≤ s) (hsT : s ≤ T) :
    iwaniecAuxWeightLowerPower level s ≤ iwaniecAuxWeightPower level T := by
  have hT : 1 ≤ T := hs.trans hsT
  have hbase := iwaniecAuxWeightBase_monotoneOn level hs hT hsT
  have hexp : 0 ≤ 5 * (s - 1) := by linarith
  unfold iwaniecAuxWeightLowerPower iwaniecAuxWeightPower
  exact (Real.rpow_le_rpow (iwaniecAuxWeightBase_pos level hs).le hbase hexp).trans
    (Real.rpow_le_rpow_of_exponent_le (iwaniecAuxWeightBase_one_le level hT) (by linarith))

theorem iwaniecCorollaryThreePrimeWeight_eq_lowerPower_mul (rank : Nat)
    {level x : Real} (hy : 1 < level) (hx : 1 < x) :
    iwaniecCorollaryThreePrimeWeight rank level x =
      iwaniecAuxWeightLowerPower level (Real.log level / Real.log x) *
        iwaniecAuxPrimeSquaredWeight rank level x := by
  rw [iwaniecCorollaryThreePrimeWeight_literal_normalization rank hy hx,
    iwaniecAuxPrimeSquaredWeight_normalized rank hy hx]
  unfold iwaniecCorollaryThreeProfile
  ring

theorem iwaniecCorollaryThreePrimeWeight_pos_exactDomain (rank : Nat)
    {level s T x : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s)
    (hsT : s ≤ T) (hx : x ∈ Set.Icc (iwaniecExpReciprocalScale (Real.log level) T)
      (iwaniecExpReciprocalScale (Real.log level) s)) :
    0 < iwaniecCorollaryThreePrimeWeight rank level x := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  obtain ⟨hx1, _hxy, htx⟩ := iwaniecReciprocalLog_coordinate_mem hy (by linarith) hsT hx
  rw [iwaniecCorollaryThreePrimeWeight_eq_lowerPower_mul rank hy hx1]
  exact mul_pos (iwaniecAuxWeightLowerPower_pos level (by linarith [htx.1]))
    (iwaniecAuxPrimeSquaredWeight_pos_on rank hy hs hsT hx)

theorem iwaniecCorollaryThreePrimeWeight_small_bound (rank : Nat)
    {level s x : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s)
    (hs0 : s ≤ iwaniecAuxSZero)
    (hx : x ∈ Set.Icc (iwaniecExpReciprocalScale (Real.log level) iwaniecAuxSZero)
      (iwaniecExpReciprocalScale (Real.log level) s)) :
    iwaniecCorollaryThreePrimeWeight rank level x ≤
      iwaniecAuxWeightPower level iwaniecAuxSZero * iwaniecAuxPrimeSquaredWeight rank level x := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  obtain ⟨hx1, _hxy, htx⟩ := iwaniecReciprocalLog_coordinate_mem hy (by linarith) hs0 hx
  have hweight := iwaniecAuxWeightLowerPower_le_upper_at level (show 1 ≤ Real.log level / Real.log x by linarith [htx.1]) htx.2
  rw [iwaniecCorollaryThreePrimeWeight_eq_lowerPower_mul rank hy hx1]
  exact mul_le_mul_of_nonneg_right hweight (iwaniecAuxPrimeSquaredWeight_pos_on rank hy hs hs0 hx).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecRealPrimeIntervalBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecWeightedRealInterval_mono_scaled (b c : Real → Real)
    {B A M : Real} (hB : 2 ≤ B) (hBA : B ≤ A)
    (hweight : ∀ x ∈ Set.Icc B A, b x ≤ M * c x) :
    iwaniecPrimeReciprocalWeightedRealInterval b B A ≤
      M * iwaniecPrimeReciprocalWeightedRealInterval c B A := by
  unfold iwaniecPrimeReciprocalWeightedRealInterval
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hprime, hpB, hpA⟩ := (iwaniec_real_prime_interval_mem (by linarith : 0 ≤ A) p).mp hp
  have hh := div_le_div_of_nonneg_right (hweight p ⟨hpB, hpA⟩) (Nat.cast_nonneg p : (0 : Real) ≤ p)
  convert hh using 1 <;> ring

/-- Closed intervals overlap only at the middle endpoint. Keeping both
copies gives this valid upper bound for nonnegative literal weights. -/
theorem iwaniecWeightedRealInterval_split_upper (b : Real → Real)
    {B M A : Real} (hB : 2 ≤ B) (hBM : B ≤ M) (hMA : M ≤ A)
    (hb : ∀ x ∈ Set.Icc B A, 0 ≤ b x) :
    iwaniecPrimeReciprocalWeightedRealInterval b B A ≤
      iwaniecPrimeReciprocalWeightedRealInterval b B M +
        iwaniecPrimeReciprocalWeightedRealInterval b M A := by
  classical
  have hM0 : 0 ≤ M := by linarith
  have hA0 : 0 ≤ A := by linarith
  let S := (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => B ≤ (p : Real))
  let f : Nat → Real := fun p => b p / (p : Real)
  have hloSet : (Nat.primesLE (Nat.floor M)).filter (fun p : Nat => B ≤ (p : Real)) =
      S.filter (fun p : Nat => (p : Real) ≤ M) := by
    ext p
    simp only [S, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hM0, Nat.le_floor_iff hA0]
    constructor
    · rintro ⟨⟨hpM, hp⟩, hpB⟩
      exact ⟨⟨⟨hpM.trans hMA, hp⟩, hpB⟩, hpM⟩
    · rintro ⟨⟨⟨_hpA, hp⟩, hpB⟩, hpM⟩
      exact ⟨⟨hpM, hp⟩, hpB⟩
  have hhiSet : (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => M ≤ (p : Real)) =
      S.filter (fun p : Nat => M ≤ (p : Real)) := by
    ext p
    simp only [S, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpA, hp⟩, hpM⟩
      exact ⟨⟨⟨hpA, hp⟩, hBM.trans hpM⟩, hpM⟩
    · rintro ⟨⟨⟨hpA, hp⟩, _hpB⟩, hpM⟩
      exact ⟨⟨hpA, hp⟩, hpM⟩
  have hlo : iwaniecPrimeReciprocalWeightedRealInterval b B M =
      ∑ p ∈ S, if (p : Real) ≤ M then f p else 0 := by
    unfold iwaniecPrimeReciprocalWeightedRealInterval
    rw [hloSet, Finset.sum_filter]
  have hhi : iwaniecPrimeReciprocalWeightedRealInterval b M A =
      ∑ p ∈ S, if M ≤ (p : Real) then f p else 0 := by
    unfold iwaniecPrimeReciprocalWeightedRealInterval
    rw [hhiSet, Finset.sum_filter]
  rw [hlo, hhi, ← Finset.sum_add_distrib]
  change (∑ p ∈ S, f p) ≤ _
  apply Finset.sum_le_sum
  intro p hp
  have hpdata := (iwaniec_real_prime_interval_mem hA0 p).mp hp
  have hfp : 0 ≤ f p := div_nonneg (hb p ⟨hpdata.2.1, hpdata.2.2⟩) (Nat.cast_nonneg p)
  by_cases hpM : (p : Real) ≤ M
  · by_cases hMp : M ≤ (p : Real)
    · simp only [if_pos hpM, if_pos hMp]
      linarith only [hfp]
    · simp only [if_pos hpM, if_neg hMp, add_zero, le_refl]
  · have hMp : M ≤ (p : Real) := le_of_not_ge hpM
    simp only [if_neg hpM, if_pos hMp, zero_add, le_refl]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecCorollaryThree_two_piece_bound {F T₀ T a b : Real}
    (hF : 0 ≤ F) (hT : T₀ ≤ T) (ha : 0 ≤ a) :
    F * T₀ * (1 + a) + F * ((T - T₀) + b * T) ≤ F * T * (1 + a + b) := by
  have hh := mul_le_mul_of_nonneg_left hT (mul_nonneg hF ha)
  nlinarith only [hh]

/-- The two cases of the actual Corollary 3 prime estimate, on the
shifted-G domain used by the count recursions. The scan's lower endpoint
is different and is not silently identified with this checked domain. -/
theorem exists_iwaniecCorollaryThree_exactDomain_constant :
    ∃ C : Real, 0 < C ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreePrimeSum rank level s ≤
        (iwaniecAuxWeightPower level (max iwaniecAuxSZero s) * iwaniecAuxG (rank + 1) s /
          Real.log level ^ 2) *
        (1 + 100 * C * iwaniecPaperXi level ^ 2 *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level))) := by
  obtain ⟨Ch, hCh, hhigh⟩ := exists_iwaniecCorollaryThree_high_constant
  obtain ⟨Cl, _hCl, hlow⟩ := exists_iwaniecCorollaryThree_low_constant
  let C := max Ch Cl
  have hC : 0 < C := hCh.trans_le (le_max_left _ _)
  have hChC : Ch ≤ C := le_max_left _ _
  have hClC : Cl ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro rank level s hy hξ hs hsξ
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let E := Real.exp (-Real.sqrt (L / ξ))
  let D := ξ ^ 2 * E
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg ξ) (Real.exp_pos _).le
  have hL : 0 < L := Real.log_pos hy
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hspos : 0 < s := by linarith
  have hs0pos : 0 < iwaniecAuxSZero := by linarith [iwaniecAuxSZero_large]
  have hG : 0 ≤ iwaniecAuxG (rank + 1) s := (iwaniecAuxG_pos (rank + 1) hs2).le
  by_cases hbig : iwaniecAuxSZero ≤ s
  · rw [max_eq_right hbig]
    have hh := hhigh rank level s hy hbig hsξ
    have hcoeff : 1 + 20 * Ch * D ≤ 1 + 100 * C * D := by
      have hc : 20 * Ch ≤ 100 * C := by linarith
      have hm := mul_le_mul_of_nonneg_right hc hD
      linarith only [hm]
    have hfactor : 0 ≤ iwaniecAuxTau rank level s / L ^ 2 :=
      div_nonneg (iwaniecAuxTau_pos rank level hs2).le (sq_nonneg L)
    have hscaled := mul_le_mul_of_nonneg_left hcoeff hfactor
    have hh' : iwaniecCorollaryThreePrimeSum rank level s ≤
        (iwaniecAuxTau rank level s / L ^ 2) * (1 + 20 * Ch * D) := by
      convert hh using 1 <;> dsimp [D, E, L, ξ] <;> ring
    have hresult := hh'.trans hscaled
    convert hresult using 1 <;> dsimp [iwaniecAuxTau, D, E, L, ξ] <;> ring
  · have hsmall : s ≤ iwaniecAuxSZero := le_of_not_ge hbig
    rw [max_eq_left hsmall]
    let B := iwaniecExpReciprocalScale L ξ
    let M := iwaniecExpReciprocalScale L iwaniecAuxSZero
    let A := iwaniecExpReciprocalScale L s
    let w := iwaniecCorollaryThreePrimeWeight rank level
    let v := iwaniecAuxPrimeSquaredWeight rank level
    let F := iwaniecAuxWeightPower level iwaniecAuxSZero
    let T₀ := iwaniecAuxG (rank + 1) iwaniecAuxSZero / L ^ 2
    let T := iwaniecAuxG (rank + 1) s / L ^ 2
    have hF : 0 ≤ F := (iwaniecAuxWeightPower_pos level (by linarith [iwaniecAuxSZero_large])).le
    have hT : 0 ≤ T := div_nonneg hG (sq_nonneg L)
    have hB : 2 ≤ B := iwaniecCorollaryThree_left_cutoff_two hy hξ
    have hBM : B ≤ M := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hs0pos hξ)
    have hMA : M ≤ A := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hspos hsmall)
    have hsplit := iwaniecWeightedRealInterval_split_upper w hB hBM hMA
      (fun x hx => (iwaniecCorollaryThreePrimeWeight_pos_exactDomain rank hy hs hsξ hx).le)
    have hsmallweight := iwaniecWeightedRealInterval_mono_scaled w v (hB.trans hBM) hMA
      (fun x hx => iwaniecCorollaryThreePrimeWeight_small_bound rank hy hs hsmall hx)
    have hhigh0 := hhigh rank level iwaniecAuxSZero hy le_rfl hξ
    have hhigh' : iwaniecPrimeReciprocalWeightedRealInterval w B M ≤ F * T₀ * (1 + 20 * Ch * D) := by
      convert hhigh0 using 1 <;> dsimp [iwaniecCorollaryThreePrimeSum, iwaniecAuxTau, w, B, M, F, T₀, D, E, L, ξ] <;> ring
    have hlow0 := hlow rank level s hy hs hsmall hξ
    have hlow' : iwaniecPrimeReciprocalWeightedRealInterval v M A ≤ (T - T₀) + 32 * Cl * D * T := by
      convert hlow0 using 1 <;> dsimp [v, M, A, T, T₀, D, E, L, ξ] <;> ring
    have hGstart : iwaniecAuxGStart (rank + 1) ≤ s := by
      unfold iwaniecAuxGStart
      split_ifs <;> linarith only [hs2]
    have hGorder := iwaniecAuxG_antitoneOn_exactDomain (rank + 1) hGstart (hGstart.trans hsmall) hsmall
    have hTorder : T₀ ≤ T := div_le_div_of_nonneg_right hGorder (sq_nonneg L)
    have hpieces := iwaniecCorollaryThree_two_piece_bound (b := 32 * Cl * D) hF hTorder
      (show 0 ≤ 20 * Ch * D by positivity)
    have hcoeff : 1 + 20 * Ch * D + 32 * Cl * D ≤ 1 + 100 * C * D := by
      have hc : 20 * Ch + 32 * Cl ≤ 100 * C := by linarith
      have hm := mul_le_mul_of_nonneg_right hc hD
      nlinarith only [hm]
    have hfinal := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hF hT)
    have hsum : iwaniecCorollaryThreePrimeSum rank level s ≤
        F * T₀ * (1 + 20 * Ch * D) + F * ((T - T₀) + 32 * Cl * D * T) := by
      exact hsplit.trans (add_le_add hhigh' (hsmallweight.trans (mul_le_mul_of_nonneg_left hlow' hF)))
    have hresult := hsum.trans (hpieces.trans hfinal)
    convert hresult using 1 <;> dsimp [F, T, D, E, L, ξ] <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryThreeStrictBand -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecStrictPrimeBand_weighted_le_real (b : Real → Real)
    {B R A : Real} (hB : 2 ≤ B) (hBA : B ≤ A) (hBR : B ≤ R)
    (hb : ∀ x ∈ Set.Icc B A, 0 ≤ b x) :
    (∑ p ∈ iwaniecStrictPrimeBand R A, b p / (p : Real)) ≤
      iwaniecPrimeReciprocalWeightedRealInterval b B A := by
  have hA0 : 0 ≤ A := by linarith
  have hsub : iwaniecStrictPrimeBand R A ⊆
      (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => B ≤ (p : Real)) := by
    intro p hp
    obtain ⟨hpA, hpR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hpA⟩ := mem_iwaniecStrictPrimePool.mp hpA
    exact (iwaniec_real_prime_interval_mem hA0 p).mpr ⟨hprime, hBR.trans hpR, hpA.le⟩
  unfold iwaniecPrimeReciprocalWeightedRealInterval
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro p hp _hnot
  have hpdata := (iwaniec_real_prime_interval_mem hA0 p).mp hp
  exact div_nonneg (hb p ⟨hpdata.2.1, hpdata.2.2⟩) (Nat.cast_nonneg p)

/-- The actual strict band in the paper's support-count recursion. The
lower cutoff is xi-1, not xi; its exact inclusion is proved and consumed. -/
theorem exists_iwaniecCorollaryThree_strict_band_constant :
    ∃ C : Real, 0 < C ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1)))
        (Real.exp (Real.log level / s)),
        iwaniecCorollaryThreePrimeWeight rank level p / (p : Real)) ≤
      (iwaniecAuxWeightPower level (max iwaniecAuxSZero s) * iwaniecAuxG (rank + 1) s /
        Real.log level ^ 2) *
        (1 + 100 * C * iwaniecPaperXi level ^ 2 *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level))) := by
  obtain ⟨C, hC, hbound⟩ := exists_iwaniecCorollaryThree_exactDomain_constant
  refine ⟨C, hC, ?_⟩
  intro rank level s hy hξ hs hsξ
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hspos : 0 < s := by linarith
  have hξsub : 0 < iwaniecPaperXi level - 1 := by linarith [iwaniecAuxSZero_large]
  have hL := Real.log_pos hy
  have hBA : Real.exp (Real.log level / iwaniecPaperXi level) ≤ Real.exp (Real.log level / s) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hspos hsξ)
  have hBR : Real.exp (Real.log level / iwaniecPaperXi level) ≤
      Real.exp (Real.log level / (iwaniecPaperXi level - 1)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hξsub (by linarith))
  have hsum := iwaniecStrictPrimeBand_weighted_le_real (iwaniecCorollaryThreePrimeWeight rank level)
    (iwaniecCorollaryThree_left_cutoff_two hy hξ) hBA hBR
    (fun x hx => (iwaniecCorollaryThreePrimeWeight_pos_exactDomain rank hy hs hsξ hx).le)
  exact hsum.trans (hbound rank level s hy hξ hs hsξ)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAChildWeightTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecPaperChild_weight_base_eq {level : Real} (hy : 1 < level)
    {p : Nat} (hp : p.Prime) (ht : 2 ≤ Real.log level / Real.log (p : Real)) :
    iwaniecAuxWeightBase (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) =
      1 + Real.log (Real.log level / Real.log (p : Real) - 1) ^ 5 / Real.log (p : Real) ^ 2 := by
  have hp0 : (0 : Real) < p := by exact_mod_cast hp.pos
  have hl : Real.log (p : Real) ≠ 0 := hp.log_ne_zero
  have hshift : Real.log level / Real.log (p : Real) - 1 ≠ 0 := by linarith
  have hdiff : Real.log level - Real.log (p : Real) ≠ 0 := by
    intro heq
    have hsame := sub_eq_zero.mp heq
    rw [hsame, div_self hl] at ht
    norm_num at ht
  have hlogchild : Real.log (level / (p : Real)) =
      (Real.log level / Real.log (p : Real) - 1) * Real.log (p : Real) := by
    rw [Real.log_div (by linarith : level ≠ 0) hp0.ne']
    field_simp [hl]
  unfold iwaniecAuxWeightBase
  rw [hlogchild]
  field_simp [hl, hshift, hdiff]
  <;> ring

theorem iwaniecPaperChild_weight_le_source_base {level : Real} (hy : 1 < level)
    {p : Nat} (hp : p.Prime) (ht : 2 ≤ Real.log level / Real.log (p : Real)) :
    iwaniecAuxWeightPower (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) ≤
      (1 + Real.log (Real.log level / Real.log (p : Real)) ^ 5 / Real.log (p : Real) ^ 2) ^
        (5 * (Real.log level / Real.log (p : Real) - 1)) := by
  let t := Real.log level / Real.log (p : Real)
  have ht1 : 1 ≤ t - 1 := by dsimp [t]; linarith
  have hlog := Real.log_le_log (show 0 < t - 1 by linarith) (show t - 1 ≤ t by linarith)
  have hpow := pow_le_pow_left₀ (Real.log_nonneg ht1) hlog 5
  have hbase : iwaniecAuxWeightBase (level / (p : Real)) (t - 1) ≤
      1 + Real.log t ^ 5 / Real.log (p : Real) ^ 2 := by
    rw [iwaniecPaperChild_weight_base_eq hy hp ht]
    have hh := div_le_div_of_nonneg_right hpow (sq_nonneg (Real.log (p : Real)))
    linarith only [hh]
  exact Real.rpow_le_rpow (iwaniecAuxWeightBase_pos (level / (p : Real)) ht1).le hbase (by linarith)

/-- Literal child level y/p and child parameter log(y/p)/log(p).
The equalities are proved before the log(t-1)<=log(t) estimate is used. -/
theorem iwaniecPaperChild_weighted_majorant_le_source (rank : Nat)
    {level : Real} (hy : 1 < level) {p : Nat} (hp : p.Prime)
    (ht : iwaniecCorollaryThreeDomainStart rank ≤ Real.log level / Real.log (p : Real)) :
    (iwaniecAuxWeightPower (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real)) *
      iwaniecAuxG rank (Real.log (level / (p : Real)) / Real.log (p : Real)) /
        Real.log (level / (p : Real)) ^ 2) * (level / (p : Real)) ≤
      level * (iwaniecCorollaryThreePrimeWeight rank level p / (p : Real)) := by
  rw [iwaniecPaperChild_logParameter (by linarith : 0 < level) hp]
  have ht2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans ht
  have hW := iwaniecPaperChild_weight_le_source_base hy hp ht2
  have harg : iwaniecAuxGStart rank ≤ Real.log level / Real.log (p : Real) - 1 := by
    unfold iwaniecCorollaryThreeDomainStart at ht
    linarith only [ht]
  have hG := (iwaniecAuxG_pos_exactDomain rank harg).le
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hG)
      (sq_nonneg (Real.log (level / (p : Real)))))
    (show 0 ≤ level / (p : Real) by positivity)
  convert hh using 1 <;> unfold iwaniecCorollaryThreePrimeWeight <;> ring

theorem iwaniecPaperBand_child_parameter_lower
    {level s R : Real} (hy : 1 < level) (hs : 0 < s) {p : Nat}
    (hp : p ∈ iwaniecStrictPrimeBand R (Real.exp (Real.log level / s))) :
    s ≤ Real.log level / Real.log (p : Real) := by
  obtain ⟨hpPool, _hpR⟩ := Finset.mem_filter.mp hp
  obtain ⟨hprime, hpA⟩ := mem_iwaniecStrictPrimePool.mp hpPool
  have hp0 : (0 : Real) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : Real) < p := by exact_mod_cast hprime.one_lt
  have hlog := Real.log_le_log hp0 hpA.le
  rw [Real.log_exp] at hlog
  apply (le_div_iff₀ (Real.log_pos hp1)).mpr
  have hh := (le_div_iff₀ hs).mp hlog
  linarith only [hh]

theorem iwaniecPaperBand_child_majorant_sum_le (rank : Nat)
    {level s R : Real} (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    (∑ p ∈ iwaniecStrictPrimeBand R (Real.exp (Real.log level / s)),
      (iwaniecAuxWeightPower (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real)) *
        iwaniecAuxG rank (Real.log (level / (p : Real)) / Real.log (p : Real)) /
          Real.log (level / (p : Real)) ^ 2) * (level / (p : Real))) ≤
      level * ∑ p ∈ iwaniecStrictPrimeBand R (Real.exp (Real.log level / s)),
        iwaniecCorollaryThreePrimeWeight rank level p / (p : Real) := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hp).1).1
  exact iwaniecPaperChild_weighted_majorant_le_source rank hy hprime
    (hs.trans (iwaniecPaperBand_child_parameter_lower hy (by linarith) hp))

theorem exists_iwaniecPaperBand_child_majorant_bound :
    ∃ C : Real, 0 < C ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        (iwaniecAuxWeightPower (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real)) *
          iwaniecAuxG rank (Real.log (level / (p : Real)) / Real.log (p : Real)) /
            Real.log (level / (p : Real)) ^ 2) * (level / (p : Real))) ≤
      level * ((iwaniecAuxWeightPower level (max iwaniecAuxSZero s) * iwaniecAuxG (rank + 1) s /
        Real.log level ^ 2) *
        (1 + 100 * C * iwaniecPaperXi level ^ 2 *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)))) := by
  obtain ⟨C, hC, hbound⟩ := exists_iwaniecCorollaryThree_strict_band_constant
  refine ⟨C, hC, ?_⟩
  intro rank level s hy hξ hs hsξ
  exact (iwaniecPaperBand_child_majorant_sum_le rank hy hs).trans
    (mul_le_mul_of_nonneg_left (hbound rank level s hy hξ hs hsξ) (by linarith))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperARecursionParameter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecAuxGStart_add_two (rank : Nat) : iwaniecAuxGStart (rank + 2) = iwaniecAuxGStart rank := by
  simp [iwaniecAuxGStart, Nat.even_add]

theorem iwaniecPaperA_recursion_parameter (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecAuxGStart (rank + 1) ≤ s) :
    iwaniecPaperA rank level s = iwaniecPaperA rank level (max (iwaniecCorollaryThreeDomainStart rank) s) ∧
      iwaniecAuxG (rank + 1) (max (iwaniecCorollaryThreeDomainStart rank) s) = iwaniecAuxG (rank + 1) s := by
  by_cases hr : Even rank
  · have hstart : iwaniecCorollaryThreeDomainStart rank = 3 := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hr]
    have hs1 : 1 ≤ s := by simpa [iwaniecAuxGStart, Nat.even_add_one, hr] using hs
    rw [hstart]
    by_cases hs3 : 3 ≤ s
    · rw [max_eq_right hs3]
      exact ⟨rfl, rfl⟩
    · have hsle : s ≤ 3 := le_of_not_ge hs3
      rw [max_eq_left hsle]
      refine ⟨iwaniecPaperA_even_initial hr hy (by linarith) hsle, ?_⟩
      simp only [iwaniecAuxG, Nat.even_add_one, hr, not_true_eq_false, if_false]
      rw [iwaniecAuxUpper_initial (le_refl 3), iwaniecAuxUpper_initial hsle]
  · have hstart : iwaniecCorollaryThreeDomainStart rank = 2 := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hr]
    have hs2 : 2 ≤ s := by simpa [iwaniecAuxGStart, Nat.even_add_one, hr] using hs
    rw [hstart, max_eq_right hs2]
    exact ⟨rfl, rfl⟩

theorem iwaniecPaperA_successor_band_recursion (n : Nat) {level s T : Real}
    (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart (n + 1) ≤ s) (hsT : s ≤ T) :
    iwaniecPaperA (n + 1) level s = iwaniecPaperA (n + 1) level T +
      ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / T)) (Real.exp (Real.log level / s)),
        iwaniecPaperA n (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) := by
  by_cases hn : Even n
  · obtain ⟨k, hk⟩ := hn
    have heq : n = 2 * k := by omega
    clear hk
    subst n
    have hs2 : 2 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, Nat.even_add_one] at hs
      exact hs
    exact iwaniecPaperA_odd_band_recursion k hy hs2 hsT
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
    have heq : n = 2 * k + 1 := by omega
    clear hk
    subst n
    have hs3 : 3 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, Nat.even_add_one] at hs
      exact hs
    simpa only [Nat.add_assoc, show (1 : Nat) + 1 = 2 by norm_num] using
      iwaniecPaperA_even_band_recursion k hy hs3 hsT

theorem iwaniecWeightPower_max_bound {level s : Real} (hs : 1 ≤ s) :
    iwaniecAuxWeightPower level (max iwaniecAuxSZero s) ≤
      iwaniecAuxWeightPower level s * iwaniecAuxWeightPower level iwaniecAuxSZero := by
  have hs0 : 1 ≤ iwaniecAuxSZero := by linarith [iwaniecAuxSZero_large]
  have hW : 1 ≤ iwaniecAuxWeightPower level s :=
    Real.one_le_rpow (iwaniecAuxWeightBase_one_le level hs) (by linarith)
  have hW0 : 1 ≤ iwaniecAuxWeightPower level iwaniecAuxSZero :=
    Real.one_le_rpow (iwaniecAuxWeightBase_one_le level hs0) (by linarith)
  by_cases hsmall : s ≤ iwaniecAuxSZero
  · rw [max_eq_left hsmall]
    have hh := mul_le_mul_of_nonneg_right hW (by linarith : 0 ≤ iwaniecAuxWeightPower level iwaniecAuxSZero)
    simpa only [one_mul] using hh
  · rw [max_eq_right (le_of_not_ge hsmall)]
    have hh := mul_le_mul_of_nonneg_left hW0 (by linarith : 0 ≤ iwaniecAuxWeightPower level s)
    simpa only [mul_one] using hh

end

end Erdos1212Kernel
end
