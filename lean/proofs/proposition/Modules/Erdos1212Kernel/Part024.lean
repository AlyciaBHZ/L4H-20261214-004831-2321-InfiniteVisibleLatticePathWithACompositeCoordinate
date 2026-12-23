import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part011
import Erdos1212Kernel.Part022
import Erdos1212Kernel.Part023
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/- Erdos1212Kernel.IwaniecLogReciprocalChange -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


def iwaniecExpReciprocalScale (L t : Real) : Real :=
  Real.exp (L / t)

def iwaniecReciprocalLogWeight
    (L : Real) (profile : Real → Real) (x : Real) : Real :=
  profile (L / Real.log x - 1) / (L - Real.log x)

theorem iwaniecExpReciprocalScale_hasDerivAt
    {L t : Real} (ht : t ≠ 0) :
    HasDerivAt (iwaniecExpReciprocalScale L)
      (-Real.exp (L / t) * L / t ^ 2) t := by
  unfold iwaniecExpReciprocalScale
  have hquot := (hasDerivAt_const t L).div (hasDerivAt_id t) ht
  have hexp := hquot.exp
  convert hexp using 1 <;> try rfl
  simp only [Pi.div_apply, id_eq]
  field_simp [ht]
  ring_nf

theorem iwaniecReciprocalLog_integrand_transform
    (profile : Real → Real) {L t : Real}
    (hL : 0 < L) (ht : 1 < t) :
    (iwaniecReciprocalLogWeight L profile
        (iwaniecExpReciprocalScale L t) *
      iwaniecLogKernel (iwaniecExpReciprocalScale L t)) *
        (-Real.exp (L / t) * L / t ^ 2) =
      -(profile (t - 1) / (L * (t - 1))) := by
  unfold iwaniecReciprocalLogWeight iwaniecExpReciprocalScale
    iwaniecLogKernel
  rw [Real.log_exp]
  have hLne : L ≠ 0 := hL.ne'
  have htne : t ≠ 0 := by linarith
  have htOne : t - 1 ≠ 0 := by linarith
  have hexp : Real.exp (L / t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hLne, htne, htOne, hexp]

/-- Exact reciprocal-logarithm change of variables behind Iwaniec 1971,
Corollary 1 to Lemma 13.  Writing `L = log y`, this is the substitution
`t = L / log x`. -/
theorem iwaniecWeightedLogKernelIntegral_reciprocalLog_change
    (profile : Real → Real) {L alpha beta : Real}
    (hL : 0 < L) (halpha : 1 < alpha) (hab : alpha ≤ beta) :
    iwaniecWeightedLogKernelIntegral
        (iwaniecReciprocalLogWeight L profile)
        (iwaniecExpReciprocalScale L beta)
        (iwaniecExpReciprocalScale L alpha) =
      L⁻¹ *
        (∫ t in alpha..beta, profile (t - 1) / (t - 1)) := by
  let scale := iwaniecExpReciprocalScale L
  let scaleDeriv := fun t : Real => -Real.exp (L / t) * L / t ^ 2
  let integrand := fun x : Real =>
    iwaniecReciprocalLogWeight L profile x * iwaniecLogKernel x
  have hbeta : 1 < beta := halpha.trans_le hab
  have hscaleDeriv : ∀ t ∈ Set.uIcc beta alpha,
      HasDerivAt scale (scaleDeriv t) t := by
    intro t ht
    have htOne : 1 < t := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hab] at ht
      exact halpha.trans_le ht.1
    exact iwaniecExpReciprocalScale_hasDerivAt (by linarith)
  have hscaleCont : ContinuousOn scale (Set.uIcc beta alpha) := by
    intro t ht
    exact (hscaleDeriv t ht).continuousAt.continuousWithinAt
  have hscaleDerivNonpos : ∀ t ∈ Set.Ioo (min beta alpha) (max beta alpha),
      scaleDeriv t ≤ 0 := by
    intro t ht
    dsimp [scaleDeriv]
    have htOne : 1 < t := by
      rw [min_eq_right hab, max_eq_left hab] at ht
      exact halpha.trans ht.1
    have htSq : 0 < t ^ 2 := sq_pos_of_pos (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.exp_pos _).le) hL.le) htSq.le
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := beta) (b := alpha) (g := integrand)
    hscaleCont
    (fun t ht => hscaleDeriv t (by
      rw [Set.uIcc_comm, Set.uIcc_of_le hab]
      rw [min_eq_right hab, max_eq_left hab] at ht
      exact ⟨ht.1.le, ht.2.le⟩))
    hscaleDerivNonpos
  have hsimplify :
      (∫ t in beta..alpha, (integrand ∘ scale) t * scaleDeriv t) =
        ∫ t in beta..alpha,
          -(profile (t - 1) / (L * (t - 1))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htOne : 1 < t := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hab] at ht
      exact halpha.trans_le ht.1
    exact iwaniecReciprocalLog_integrand_transform profile hL htOne
  unfold iwaniecWeightedLogKernelIntegral
  change (∫ x in scale beta..scale alpha, integrand x) = _
  rw [← hsubst, hsimplify]
  have hfactor :
      (∫ t in beta..alpha,
          -(profile (t - 1) / (L * (t - 1)))) =
        (-L⁻¹) *
          (∫ t in beta..alpha, profile (t - 1) / (t - 1)) := by
    calc
      (∫ t in beta..alpha,
          -(profile (t - 1) / (L * (t - 1)))) =
        ∫ t in beta..alpha,
          (-L⁻¹) * (profile (t - 1) / (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htOne : 1 < t := by
          rw [Set.uIcc_comm, Set.uIcc_of_le hab] at ht
          exact halpha.trans_le ht.1
        have htne : t - 1 ≠ 0 := by linarith
        field_simp [hL.ne', htne]
      _ = (-L⁻¹) *
          (∫ t in beta..alpha, profile (t - 1) / (t - 1)) := by
        rw [intervalIntegral.integral_const_mul]
  rw [hfactor, intervalIntegral.integral_symm]
  ring

theorem intervalIntegral_one_div_sub_one_general
    {alpha beta : Real} (halpha : 1 < alpha) (hab : alpha ≤ beta) :
    (∫ t in alpha..beta, (1 : Real) / (t - 1)) =
      Real.log ((beta - 1) / (alpha - 1)) := by
  let primitive := fun t : Real => Real.log (t - 1)
  have hderiv : ∀ t ∈ Set.uIcc alpha beta,
      HasDerivAt primitive ((1 : Real) / (t - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htNe : t - 1 ≠ 0 := by linarith [ht.1]
    dsimp [primitive]
    simpa [one_div] using ((hasDerivAt_id t).sub_const 1).log htNe
  have hint : IntervalIntegrable (fun t : Real => (1 : Real) / (t - 1))
      volume alpha beta := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hsub : ContinuousOn (fun t : Real => t - 1)
        (Set.Icc alpha beta) := by fun_prop
    apply continuousOn_const.div hsub
    intro t ht
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [primitive]
  rw [← Real.log_div (by linarith : beta - 1 ≠ 0)
    (by linarith : alpha - 1 ≠ 0)]

/-- Constant-profile specialization, matching the main integral in Iwaniec
1971, Corollary 2. -/
theorem iwaniecWeightedLogKernelIntegral_reciprocalLog_constant
    {L alpha beta : Real}
    (hL : 0 < L) (halpha : 1 < alpha) (hab : alpha ≤ beta) :
    iwaniecWeightedLogKernelIntegral
        (iwaniecReciprocalLogWeight L (fun _t => 1))
        (iwaniecExpReciprocalScale L beta)
        (iwaniecExpReciprocalScale L alpha) =
      L⁻¹ * Real.log ((beta - 1) / (alpha - 1)) := by
  rw [iwaniecWeightedLogKernelIntegral_reciprocalLog_change
    (fun _t => 1) hL halpha hab]
  rw [intervalIntegral_one_div_sub_one_general halpha hab]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecReciprocalLogConstantWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecReciprocalLogConstantWeight (L x : Real) : Real :=
  iwaniecReciprocalLogWeight L (fun _t => 1) x

theorem iwaniecReciprocalLogConstantWeight_eq
    (L x : Real) :
    iwaniecReciprocalLogConstantWeight L x =
      (L - Real.log x)⁻¹ := by
  unfold iwaniecReciprocalLogConstantWeight iwaniecReciprocalLogWeight
  simp [one_div]

theorem iwaniecReciprocalLogConstantWeight_pos
    {L x : Real} (hx : x ∈ Set.Ioo (1 : Real) (Real.exp L)) :
    0 < iwaniecReciprocalLogConstantWeight L x := by
  rw [iwaniecReciprocalLogConstantWeight_eq]
  apply inv_pos.mpr
  exact sub_pos.mpr ((Real.log_lt_iff_lt_exp (zero_lt_one.trans hx.1)).2 hx.2)

theorem iwaniecReciprocalLogConstantWeight_continuousOn
    (L : Real) :
    ContinuousOn (iwaniecReciprocalLogConstantWeight L)
      (Set.Ioo (1 : Real) (Real.exp L)) := by
  intro x hx
  rw [show iwaniecReciprocalLogConstantWeight L =
      (fun y : Real => (L - Real.log y)⁻¹) by
    funext y
    exact iwaniecReciprocalLogConstantWeight_eq L y]
  have hxPos : 0 < x := zero_lt_one.trans hx.1
  have hdenPos : 0 < L - Real.log x :=
    sub_pos.mpr ((Real.log_lt_iff_lt_exp hxPos).2 hx.2)
  exact (continuousAt_const.sub (Real.continuousAt_log hxPos.ne')).inv₀
    hdenPos.ne' |>.continuousWithinAt

theorem iwaniecReciprocalLogConstantWeight_monotoneOn
    (L : Real) :
    MonotoneOn (iwaniecReciprocalLogConstantWeight L)
      (Set.Ioo (1 : Real) (Real.exp L)) := by
  intro x hx y hy hxy
  rw [iwaniecReciprocalLogConstantWeight_eq,
    iwaniecReciprocalLogConstantWeight_eq]
  have hxPos : 0 < x := zero_lt_one.trans hx.1
  have hyPos : 0 < y := zero_lt_one.trans hy.1
  have hlog : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hxPos hyPos hxy
  have hdenYPos : 0 < L - Real.log y :=
    sub_pos.mpr ((Real.log_lt_iff_lt_exp hyPos).2 hy.2)
  exact inv_anti₀ hdenYPos (sub_le_sub_left hlog L)

theorem iwaniecReciprocalLogConstantWeight_nonnegOn
    (L : Real) :
    ∀ x ∈ Set.Ioo (1 : Real) (Real.exp L),
      0 ≤ iwaniecReciprocalLogConstantWeight L x := by
  intro x hx
  exact (iwaniecReciprocalLogConstantWeight_pos hx).le

/-- Exact evaluation at arbitrary real endpoints inside `(1, exp L)`.  The
parameters are the paper's `alpha = L/log A`, `beta = L/log B`. -/
theorem iwaniecWeightedLogKernelIntegral_constantWeight_eval
    {L B A : Real} (hL : 0 < L) (hB : 1 < B)
    (hBA : B ≤ A) (hA : A < Real.exp L) :
    iwaniecWeightedLogKernelIntegral
        (iwaniecReciprocalLogConstantWeight L) B A =
      L⁻¹ * Real.log
        (((L / Real.log B) - 1) / ((L / Real.log A) - 1)) := by
  have hAOne : 1 < A := hB.trans_le hBA
  have hlogBPos : 0 < Real.log B := Real.log_pos hB
  have hlogAPos : 0 < Real.log A := Real.log_pos hAOne
  have hlogAL : Real.log A < L :=
    (Real.log_lt_iff_lt_exp (zero_lt_one.trans hAOne)).2 hA
  have hlogBL : Real.log B < L :=
    (Real.log_le_log (zero_lt_one.trans hB) hBA).trans_lt hlogAL
  let alpha := L / Real.log A
  let beta := L / Real.log B
  have halpha : 1 < alpha := by
    dsimp [alpha]
    exact (lt_div_iff₀ hlogAPos).2 (by simpa using hlogAL)
  have hab : alpha ≤ beta := by
    dsimp [alpha, beta]
    rw [div_le_div_iff₀ hlogAPos hlogBPos]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans hB) hBA) hL.le
  have hscaleA : iwaniecExpReciprocalScale L alpha = A := by
    unfold iwaniecExpReciprocalScale
    dsimp [alpha]
    have hlogAne : Real.log A ≠ 0 := hlogAPos.ne'
    have hquot : L / (L / Real.log A) = Real.log A := by
      field_simp [hL.ne', hlogAne]
    rw [hquot]
    rw [Real.exp_log (zero_lt_one.trans hAOne)]
  have hscaleB : iwaniecExpReciprocalScale L beta = B := by
    unfold iwaniecExpReciprocalScale
    dsimp [beta]
    have hlogBne : Real.log B ≠ 0 := hlogBPos.ne'
    have hquot : L / (L / Real.log B) = Real.log B := by
      field_simp [hL.ne', hlogBne]
    rw [hquot]
    rw [Real.exp_log (zero_lt_one.trans hB)]
  have hchange := iwaniecWeightedLogKernelIntegral_reciprocalLog_constant
    hL halpha hab
  unfold iwaniecReciprocalLogConstantWeight
  rw [hscaleB, hscaleA] at hchange
  simpa [alpha, beta] using hchange

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecReciprocalLogProfileWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The paper's upper cutoff, including its endpoint. -/
def iwaniecReciprocalLogProfileDomain (L start : Real) : Set Real :=
  Set.Ioc 1 (Real.exp (L / (start + 1)))

theorem iwaniecReciprocalLogProfileDomain_bounds
    {L start x : Real} (hL : 0 < L) (hstart : 0 < start)
    (hx : x ∈ iwaniecReciprocalLogProfileDomain L start) :
    0 < Real.log x ∧ Real.log x < L ∧ start ≤ L / Real.log x - 1 := by
  have hxOne : 1 < x := hx.1
  have hlogPos : 0 < Real.log x := Real.log_pos hxOne
  have hstartOne : 0 < start + 1 := by linarith
  have hlogUpper : Real.log x ≤ L / (start + 1) := by
    exact (Real.log_le_iff_le_exp (zero_lt_one.trans hxOne)).2 hx.2
  have hdivL : L / (start + 1) < L := by
    rw [div_lt_iff₀ hstartOne]
    nlinarith
  refine ⟨hlogPos, hlogUpper.trans_lt hdivL, ?_⟩
  have hprod : (start + 1) * Real.log x ≤ L := by
    have h := (le_div_iff₀ hstartOne).1 hlogUpper
    nlinarith
  have hratio : start + 1 ≤ L / Real.log x :=
    (le_div_iff₀ hlogPos).2 hprod
  linarith

theorem iwaniecReciprocalLogProfileDomain_subset
    {L start : Real} (hL : 0 < L) (hstart : 0 < start) :
    iwaniecReciprocalLogProfileDomain L start ⊆ Set.Ioo 1 (Real.exp L) := by
  intro x hx
  have hbounds := iwaniecReciprocalLogProfileDomain_bounds hL hstart hx
  exact ⟨hx.1, (Real.log_lt_iff_lt_exp (zero_lt_one.trans hx.1)).1 hbounds.2.1⟩

theorem iwaniecReciprocalLogWeight_eq_profile_mul
    (L : Real) (profile : Real → Real) (x : Real) :
    iwaniecReciprocalLogWeight L profile x =
      profile (L / Real.log x - 1) * iwaniecReciprocalLogConstantWeight L x := by
  rw [iwaniecReciprocalLogConstantWeight_eq]
  rfl

theorem iwaniecReciprocalLogWeight_nonneg
    (profile : Real → Real) {L start x : Real}
    (hL : 0 < L) (hstart : 0 < start)
    (hprofile : ∀ s ∈ Set.Ici start, 0 ≤ profile s)
    (hx : x ∈ iwaniecReciprocalLogProfileDomain L start) :
    0 ≤ iwaniecReciprocalLogWeight L profile x := by
  rw [iwaniecReciprocalLogWeight_eq_profile_mul]
  have hbounds := iwaniecReciprocalLogProfileDomain_bounds hL hstart hx
  exact mul_nonneg (hprofile _ hbounds.2.2)
    (iwaniecReciprocalLogConstantWeight_pos
      (iwaniecReciprocalLogProfileDomain_subset hL hstart hx)).le

theorem iwaniecReciprocalLogWeight_continuousOn
    (profile : Real → Real) {L start : Real}
    (hL : 0 < L) (hstart : 0 < start)
    (hprofile : ContinuousOn profile (Set.Ici start)) :
    ContinuousOn (iwaniecReciprocalLogWeight L profile)
      (iwaniecReciprocalLogProfileDomain L start) := by
  have harg : ContinuousOn (fun x : Real => L / Real.log x - 1)
      (iwaniecReciprocalLogProfileDomain L start) := by
    refine (continuousOn_const.div ?_ ?_).sub continuousOn_const
    · exact Real.continuousOn_log.mono (fun x hx => by
        exact ne_of_gt (zero_lt_one.trans hx.1))
    · intro x hx
      exact (iwaniecReciprocalLogProfileDomain_bounds hL hstart hx).1.ne'
  have hcomp := hprofile.comp harg (fun x hx =>
    (iwaniecReciprocalLogProfileDomain_bounds hL hstart hx).2.2)
  have hweight := (iwaniecReciprocalLogConstantWeight_continuousOn L).mono
    (iwaniecReciprocalLogProfileDomain_subset hL hstart)
  have hmul := hcomp.mul hweight
  apply hmul.congr
  intro x hx
  exact iwaniecReciprocalLogWeight_eq_profile_mul L profile x

theorem iwaniecReciprocalLogWeight_monotoneOn
    (profile : Real → Real) {L start : Real}
    (hL : 0 < L) (hstart : 0 < start)
    (hprofileNonneg : ∀ s ∈ Set.Ici start, 0 ≤ profile s)
    (hprofileAnti : AntitoneOn profile (Set.Ici start)) :
    MonotoneOn (iwaniecReciprocalLogWeight L profile)
      (iwaniecReciprocalLogProfileDomain L start) := by
  intro x hx y hy hxy
  have hxBounds := iwaniecReciprocalLogProfileDomain_bounds hL hstart hx
  have hyBounds := iwaniecReciprocalLogProfileDomain_bounds hL hstart hy
  have harg : L / Real.log y - 1 ≤ L / Real.log x - 1 := by
    apply sub_le_sub_right
    rw [div_le_div_iff₀ hyBounds.1 hxBounds.1]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans hx.1) hxy) hL.le
  have hprofileLe := hprofileAnti hyBounds.2.2 hxBounds.2.2 harg
  have hweightLe := iwaniecReciprocalLogConstantWeight_monotoneOn L
    (iwaniecReciprocalLogProfileDomain_subset hL hstart hx)
    (iwaniecReciprocalLogProfileDomain_subset hL hstart hy) hxy
  rw [iwaniecReciprocalLogWeight_eq_profile_mul,
    iwaniecReciprocalLogWeight_eq_profile_mul]
  exact mul_le_mul hprofileLe hweightLe
    (iwaniecReciprocalLogConstantWeight_pos
      (iwaniecReciprocalLogProfileDomain_subset hL hstart hx)).le
    (hprofileNonneg _ hyBounds.2.2)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecParityReciprocalLogWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecParityProfileStart_add_one (r : Nat) :
    iwaniecParityProfileStart r + 1 = (5 + (-1 : Real) ^ r) / 2 := by
  rw [neg_one_pow_eq_ite]
  unfold iwaniecParityProfileStart
  split_ifs <;> norm_num

/-- The nonconstant weight in Corollary 1 to Lemma 13, with `L=log y`. -/
def iwaniecParityReciprocalLogWeight (r : Nat) (L : Real) : Real → Real :=
  iwaniecReciprocalLogWeight L (iwaniecParitySieveProfile r)

theorem iwaniecParityReciprocalLogWeight_nonneg
    (r : Nat) {L x : Real} (hL : 0 < L)
    (hx : x ∈ iwaniecReciprocalLogProfileDomain L (iwaniecParityProfileStart r)) :
    0 ≤ iwaniecParityReciprocalLogWeight r L x := by
  exact iwaniecReciprocalLogWeight_nonneg _ hL
    (zero_lt_one.trans_le (one_le_iwaniecParityProfileStart r))
    (fun _ hs => iwaniecParitySieveProfile_nonneg_exactDomain r hs) hx

theorem iwaniecParityReciprocalLogWeight_continuousOn
    (r : Nat) {L : Real} (hL : 0 < L) :
    ContinuousOn (iwaniecParityReciprocalLogWeight r L)
      (iwaniecReciprocalLogProfileDomain L (iwaniecParityProfileStart r)) := by
  exact iwaniecReciprocalLogWeight_continuousOn _ hL
    (zero_lt_one.trans_le (one_le_iwaniecParityProfileStart r))
    (iwaniecParitySieveProfile_continuousOn_exactDomain r)

theorem iwaniecParityReciprocalLogWeight_monotoneOn
    (r : Nat) {L : Real} (hL : 0 < L) :
    MonotoneOn (iwaniecParityReciprocalLogWeight r L)
      (iwaniecReciprocalLogProfileDomain L (iwaniecParityProfileStart r)) := by
  exact iwaniecReciprocalLogWeight_monotoneOn _ hL
    (zero_lt_one.trans_le (one_le_iwaniecParityProfileStart r))
    (fun _ hs => iwaniecParitySieveProfile_nonneg_exactDomain r hs)
    (iwaniecParitySieveProfile_antitoneOn_exactDomain r)

theorem iwaniecExpReciprocalScale_div_log
    {L x : Real} (hL : L ≠ 0) (hx : 0 < x) :
    iwaniecExpReciprocalScale L (L / Real.log x) = x := by
  unfold iwaniecExpReciprocalScale
  have hquot : L / (L / Real.log x) = Real.log x := by
    by_cases hlog : Real.log x = 0
    · simp [hlog]
    · field_simp [hL, hlog]
  rw [hquot, Real.exp_log hx]

theorem iwaniecWeightedLogKernelIntegral_profile_eval
    (profile : Real → Real) {L B A : Real}
    (hL : 0 < L) (hB : 1 < B) (hBA : B ≤ A) (hA : A < Real.exp L) :
    iwaniecWeightedLogKernelIntegral (iwaniecReciprocalLogWeight L profile) B A =
      L⁻¹ * (∫ t in (L / Real.log A)..(L / Real.log B),
        profile (t - 1) / (t - 1)) := by
  have hAOne := hB.trans_le hBA
  have hlogA := Real.log_pos hAOne
  have hlogB := Real.log_pos hB
  have hAlpha : 1 < L / Real.log A := by
    rw [lt_div_iff₀ hlogA, one_mul]
    exact (Real.log_lt_iff_lt_exp (zero_lt_one.trans hAOne)).2 hA
  have hOrder : L / Real.log A ≤ L / Real.log B := by
    rw [div_le_div_iff₀ hlogA hlogB]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans hB) hBA) hL.le
  have hchange := iwaniecWeightedLogKernelIntegral_reciprocalLog_change
    profile hL hAlpha hOrder
  rwa [iwaniecExpReciprocalScale_div_log hL.ne' (zero_lt_one.trans hB),
    iwaniecExpReciprocalScale_div_log hL.ne' (zero_lt_one.trans hAOne)] at hchange

/-- Paper Corollary 1 endpoint convention, with its sharp parity-dependent
lower range and its exact integral orientation. -/
theorem iwaniecParityReciprocalLogWeight_integral
    (r : Nat) {L alpha beta : Real} (hL : 0 < L)
    (halpha : (5 + (-1 : Real) ^ r) / 2 ≤ alpha) (hab : alpha ≤ beta) :
    iwaniecWeightedLogKernelIntegral (iwaniecParityReciprocalLogWeight r L)
      (iwaniecExpReciprocalScale L beta) (iwaniecExpReciprocalScale L alpha) =
      L⁻¹ * (∫ t in alpha..beta, iwaniecParitySieveProfile r (t - 1) / (t - 1)) := by
  apply iwaniecWeightedLogKernelIntegral_reciprocalLog_change _ hL _ hab
  rw [← iwaniecParityProfileStart_add_one] at halpha
  have := one_le_iwaniecParityProfileStart r
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeWeightedCorollaryOne -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecCorollaryOneMain (r : Nat) (L B A : Real) : Real :=
  L⁻¹ * (∫ t in (L / Real.log A)..(L / Real.log B),
    iwaniecParitySieveProfile r (t - 1) / (t - 1))

/-- The full parity-sensitive nonconstant profile has now been consumed by
the weighted prime-integral estimate.  This retains qualitative errors and
the last unit interval; it does not assert Lemma 13's effective error rate. -/
theorem eventually_iwaniecPrimeWeightedCorollaryOne
    {epsilon delta : Real} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ B₀ : Nat, ∀ r : Nat, ∀ L : Real, ∀ B A : Nat,
      B₀ ≤ B → B ≤ A → 0 < L →
      ((A + 1 : Nat) : Real) ≤ Real.exp (L / (iwaniecParityProfileStart r + 1)) →
      iwaniecCorollaryOneMain r L B A -
          2 * epsilon * iwaniecParityReciprocalLogWeight r L A ≤
        iwaniecPrimeReciprocalWeightedInterval
          (fun n => iwaniecParityReciprocalLogWeight r L n) B A ∧
      iwaniecPrimeReciprocalWeightedInterval
          (fun n => iwaniecParityReciprocalLogWeight r L n) B A ≤
        iwaniecCorollaryOneMain r L B A +
          delta * iwaniecCorollaryOneMain r L B A +
          (1 + delta) * iwaniecCorollaryOneMain r L A (A + 1 : Nat) +
          2 * epsilon * iwaniecParityReciprocalLogWeight r L A := by
  obtain ⟨B₁, hB₁⟩ :=
    eventually_iwaniecWeightedPrimeIntegral_target_bounds hepsilon hdelta
  refine ⟨max 3 B₁, ?_⟩
  intro r L B A hB hBA hL hcutoff
  have hBThree : 3 ≤ B := (Nat.le_max_left 3 B₁).trans hB
  have hBBase : B₁ ≤ B := (Nat.le_max_right 3 B₁).trans hB
  have hstart : 0 < iwaniecParityProfileStart r :=
    zero_lt_one.trans_le (one_le_iwaniecParityProfileStart r)
  have hsubset :
      Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real) ⊆
        iwaniecReciprocalLogProfileDomain L (iwaniecParityProfileStart r) := by
    intro x hx
    have hpred : (2 : Real) ≤ ((B - 1 : Nat) : Real) := by
      exact_mod_cast (show 2 ≤ B - 1 by omega)
    exact ⟨lt_of_lt_of_le one_lt_two (hpred.trans hx.1), hx.2.trans hcutoff⟩
  have hbounds := hB₁ B A (iwaniecParityReciprocalLogWeight r L)
    hBBase hBA
    ((iwaniecParityReciprocalLogWeight_continuousOn r hL).mono hsubset)
    ((iwaniecParityReciprocalLogWeight_monotoneOn r hL).mono hsubset)
    (fun x hx => iwaniecParityReciprocalLogWeight_nonneg r hL (hsubset hx))
  have hBOne : (1 : Real) < B := by exact_mod_cast (show 1 < B by omega)
  have hAOne : (1 : Real) < A := by exact_mod_cast (show 1 < A by omega)
  have hASucc : (A : Real) < ((A + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self A
  have hnextDomain : ((A + 1 : Nat) : Real) ∈
      iwaniecReciprocalLogProfileDomain L (iwaniecParityProfileStart r) :=
    ⟨hAOne.trans hASucc, hcutoff⟩
  have hnextExp : ((A + 1 : Nat) : Real) < Real.exp L :=
    (iwaniecReciprocalLogProfileDomain_subset hL hstart hnextDomain).2
  have hmain := iwaniecWeightedLogKernelIntegral_profile_eval
    (iwaniecParitySieveProfile r) hL hBOne (by exact_mod_cast hBA)
    (hASucc.trans hnextExp)
  have hendpoint := iwaniecWeightedLogKernelIntegral_profile_eval
    (iwaniecParitySieveProfile r) hL hAOne hASucc.le hnextExp
  change iwaniecWeightedLogKernelIntegral (iwaniecParityReciprocalLogWeight r L)
    B A = iwaniecCorollaryOneMain r L B A at hmain
  change iwaniecWeightedLogKernelIntegral (iwaniecParityReciprocalLogWeight r L)
    A (A + 1 : Nat) = iwaniecCorollaryOneMain r L A (A + 1 : Nat) at hendpoint
  rwa [hmain, hendpoint] at hbounds

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeWeightedCorollaryTwo -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecCorollaryTwoMain (L B A : Real) : Real :=
  L⁻¹ * Real.log
    (((L / Real.log B) - 1) / ((L / Real.log A) - 1))

def iwaniecCorollaryTwoEndpoint (L A : Real) : Real :=
  L⁻¹ * Real.log
    (((L / Real.log A) - 1) /
      ((L / Real.log (A + 1)) - 1))

/-- Qualitative, fully explicit version of Iwaniec 1971, Corollary 2.  The
effective exponential rate is replaced by arbitrary `epsilon, delta`, while
the target main term and final endpoint interval are evaluated exactly. -/
theorem eventually_iwaniecPrimeWeightedCorollaryTwo
    {epsilon delta : Real} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ B₀ : Nat, ∀ L : Real, ∀ B A : Nat,
      B₀ ≤ B → B ≤ A → 0 < L →
      ((A + 1 : Nat) : Real) < Real.exp L →
      iwaniecCorollaryTwoMain L B A -
          2 * epsilon * (L - Real.log A)⁻¹ ≤
        iwaniecPrimeReciprocalWeightedInterval
          (fun n => iwaniecReciprocalLogConstantWeight L n) B A ∧
      iwaniecPrimeReciprocalWeightedInterval
          (fun n => iwaniecReciprocalLogConstantWeight L n) B A ≤
        iwaniecCorollaryTwoMain L B A +
          delta * iwaniecCorollaryTwoMain L B A +
          (1 + delta) * iwaniecCorollaryTwoEndpoint L A +
          2 * epsilon * (L - Real.log A)⁻¹ := by
  obtain ⟨B₁, hB₁⟩ :=
    eventually_iwaniecWeightedPrimeIntegral_target_bounds hepsilon hdelta
  refine ⟨max 3 B₁, ?_⟩
  intro L B A hB hBA hL hAexp
  have hBThree : 3 ≤ B := (Nat.le_max_left 3 B₁).trans hB
  have hBBase : B₁ ≤ B := (Nat.le_max_right 3 B₁).trans hB
  have hsubset :
      Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real) ⊆
        Set.Ioo (1 : Real) (Real.exp L) := by
    intro x hx
    have hpred : (2 : Real) ≤ ((B - 1 : Nat) : Real) := by
      norm_cast
      omega
    exact ⟨lt_of_lt_of_le one_lt_two (hpred.trans hx.1),
      hx.2.trans_lt hAexp⟩
  have hbounds := hB₁ B A (iwaniecReciprocalLogConstantWeight L)
    hBBase hBA
    ((iwaniecReciprocalLogConstantWeight_continuousOn L).mono hsubset)
    ((iwaniecReciprocalLogConstantWeight_monotoneOn L).mono hsubset)
    (fun x hx => iwaniecReciprocalLogConstantWeight_nonnegOn L x
      (hsubset hx))
  have hBOne : (1 : Real) < B := by exact_mod_cast (show 1 < B by omega)
  have hAOne : (1 : Real) < A := by exact_mod_cast (show 1 < A by omega)
  have hAASucc : (A : Real) < ((A + 1 : Nat) : Real) := by
    exact_mod_cast (show A < A + 1 by omega)
  have hARealExp : (A : Real) < Real.exp L := hAASucc.trans hAexp
  have hmain := iwaniecWeightedLogKernelIntegral_constantWeight_eval
    hL hBOne (by exact_mod_cast hBA) hARealExp
  have hendpoint := iwaniecWeightedLogKernelIntegral_constantWeight_eval
    hL hAOne hAASucc.le hAexp
  rw [hmain, hendpoint,
    iwaniecReciprocalLogConstantWeight_eq] at hbounds
  simpa [iwaniecCorollaryTwoMain, iwaniecCorollaryTwoEndpoint] using hbounds

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecEffectiveWeightedCorollaries -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


theorem iwaniecWeightedLogKernelIntegral_eq_div_integral (b : Real → Real) (B A : Real) :
    iwaniecWeightedLogKernelIntegral b B A = ∫ x in B..A, b x / (x * Real.log x) := by
  unfold iwaniecWeightedLogKernelIntegral
  apply intervalIntegral.integral_congr
  intro x _hx
  unfold iwaniecLogKernel
  ring

theorem exists_iwaniecPrimeWeightedCorollaryTwo_effective :
    ∃ C : Real, 0 < C ∧ ∀ L B A : Real, 0 < L → 2 ≤ B → B ≤ A → A < Real.exp L →
      |iwaniecPrimeReciprocalWeightedRealInterval (iwaniecReciprocalLogConstantWeight L) B A -
        iwaniecCorollaryTwoMain L B A| ≤
          C * (L - Real.log A)⁻¹ * Real.exp (-Real.sqrt (Real.log B)) := by
  obtain ⟨C, hC, hsource⟩ := exists_iwaniecLemma13_real_constant
  refine ⟨C, hC, ?_⟩
  intro L B A hL hB hBA hA
  have hsubset : Icc B A ⊆ Ioo (1 : Real) (Real.exp L) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans_lt hA⟩
  have hh := hsource (iwaniecReciprocalLogConstantWeight L) B A hB hBA
    ((iwaniecReciprocalLogConstantWeight_monotoneOn L).mono hsubset)
    (fun x hx => iwaniecReciprocalLogConstantWeight_nonnegOn L x (hsubset hx))
  rw [← iwaniecWeightedLogKernelIntegral_eq_div_integral,
    iwaniecWeightedLogKernelIntegral_constantWeight_eval hL (by linarith) hBA hA,
    iwaniecReciprocalLogConstantWeight_eq] at hh
  exact hh

theorem exists_iwaniecPrimeWeightedCorollaryOne_effective :
    ∃ C : Real, 0 < C ∧ ∀ (r : Nat) (L B A : Real), 0 < L → 2 ≤ B → B ≤ A →
      A ≤ Real.exp (L / (iwaniecParityProfileStart r + 1)) →
      |iwaniecPrimeReciprocalWeightedRealInterval (iwaniecParityReciprocalLogWeight r L) B A -
        iwaniecCorollaryOneMain r L B A| ≤
          C * iwaniecParityReciprocalLogWeight r L A * Real.exp (-Real.sqrt (Real.log B)) := by
  obtain ⟨C, hC, hsource⟩ := exists_iwaniecLemma13_real_constant
  refine ⟨C, hC, ?_⟩
  intro r L B A hL hB hBA hcutoff
  have hstart : 0 < iwaniecParityProfileStart r :=
    zero_lt_one.trans_le (one_le_iwaniecParityProfileStart r)
  have hsubset : Icc B A ⊆ iwaniecReciprocalLogProfileDomain L (iwaniecParityProfileStart r) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans hcutoff⟩
  have hAexp : A < Real.exp L :=
    (iwaniecReciprocalLogProfileDomain_subset hL hstart (hsubset ⟨hBA, le_rfl⟩)).2
  have hh := hsource (iwaniecParityReciprocalLogWeight r L) B A hB hBA
    ((iwaniecParityReciprocalLogWeight_monotoneOn r hL).mono hsubset)
    (fun x hx => iwaniecParityReciprocalLogWeight_nonneg r hL (hsubset hx))
  rw [← iwaniecWeightedLogKernelIntegral_eq_div_integral] at hh
  have hmain := iwaniecWeightedLogKernelIntegral_profile_eval
    (iwaniecParitySieveProfile r) hL (show 1 < B by linarith) hBA hAexp
  change iwaniecWeightedLogKernelIntegral (iwaniecParityReciprocalLogWeight r L) B A =
    iwaniecCorollaryOneMain r L B A at hmain
  rwa [hmain] at hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCorollaryTwoSource -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Corollary 2 in the paper's alpha,beta coordinates, writing L=log y.
The original range 2 <= alpha <= beta <= L/2 is retained. -/
theorem exists_iwaniecCorollaryTwo_source_constant :
    ∃ C : Real, 0 < C ∧ ∀ L α β : Real, 2 ≤ α → α ≤ β → β ≤ L / 2 →
      |iwaniecPrimeReciprocalWeightedRealInterval (iwaniecReciprocalLogConstantWeight L)
          (Real.exp (L / β)) (Real.exp (L / α)) -
        Real.log ((β - 1) / (α - 1)) * L⁻¹| ≤
          C * Real.exp (-Real.sqrt (L / β)) := by
  obtain ⟨C, hC, hcore⟩ := exists_iwaniecPrimeWeightedCorollaryTwo_effective
  refine ⟨C, hC, ?_⟩
  intro L α β hα hαβ hβ
  have hαpos : 0 < α := by linarith
  have hβpos : 0 < β := by linarith
  have hL : 0 < L := by linarith
  have hL4 : 4 ≤ L := by linarith
  let A := Real.exp (L / α)
  let B := Real.exp (L / β)
  have hquotβ : 2 ≤ L / β := (le_div_iff₀ hβpos).mpr (by linarith)
  have hB : 2 ≤ B := Real.exp_one_gt_two.le.trans
    (Real.exp_le_exp.mpr (show 1 ≤ L / β by linarith))
  have hBA : B ≤ A := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hαpos hαβ)
  have hquotα : L / α ≤ L / 2 := div_le_div_of_nonneg_left hL.le (by norm_num) hα
  have hA : A < Real.exp L := Real.exp_lt_exp.mpr (by linarith)
  have hmain : iwaniecCorollaryTwoMain L B A = Real.log ((β - 1) / (α - 1)) * L⁻¹ := by
    have hdivA : L / Real.log A = α := by
      dsimp [A]
      rw [Real.log_exp]
      field_simp [hL.ne', hαpos.ne']
    have hdivB : L / Real.log B = β := by
      dsimp [B]
      rw [Real.log_exp]
      field_simp [hL.ne', hβpos.ne']
    unfold iwaniecCorollaryTwoMain
    rw [hdivA, hdivB, mul_comm]
  have hden : 1 ≤ L - Real.log A := by dsimp [A]; rw [Real.log_exp]; linarith
  have hweight : (L - Real.log A)⁻¹ ≤ 1 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 1) hden
    simpa only [one_div, inv_one] using hh
  have hh := hcore L B A hL hB hBA hA
  rw [hmain] at hh
  have herr := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hweight hC.le) (Real.exp_pos _).le)
  simpa only [B, A, Real.log_exp, mul_one] using herr

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2ClosedMain -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Exact separation into the two prime sums displayed in Lemma 16. -/
theorem iwaniecPaperD2_closed_main_split {level : Real} (hy : 0 < level) (s : Real) :
    iwaniecPaperD2ClosedOuterMain level s =
      3 * iwaniecPrimeReciprocalWeightedRealInterval (iwaniecReciprocalLogConstantWeight (Real.log level))
        (Real.exp (Real.log level / 4)) (Real.exp (Real.log level / s)) -
      iwaniecPrimeLogReciprocalRealInterval (Real.exp (Real.log level / 4)) (Real.exp (Real.log level / s)) := by
  unfold iwaniecPaperD2ClosedOuterMain iwaniecPaperD2ClosedOuterBand iwaniecClosedPrimeBand
    iwaniecPrimeReciprocalWeightedRealInterval iwaniecPrimeLogReciprocalRealInterval
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpPrime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  rw [iwaniecReciprocalLogConstantWeight_eq, Real.log_div hy.ne' hp0.ne']
  ring

/-- The paper's g₂ profile is obtained from the actual closed outer
sum by Corollary 2 and Lemma 14, with their original parameters. -/
theorem exists_iwaniecPaperD2_closed_outer_error :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 1 < level → 8 ≤ Real.log level → 2 ≤ s → s ≤ 4 →
      |iwaniecPaperD2ClosedOuterMain level s - iwaniecGTwo s / Real.log level| ≤
        C * Real.exp (-Real.sqrt (Real.log level / 4)) := by
  obtain ⟨A, hA, hcor⟩ := exists_iwaniecCorollaryTwo_source_constant
  obtain ⟨B, hB, hlemma⟩ := exists_iwaniecLemma14_real_constant
  refine ⟨3 * A + B, by positivity, ?_⟩
  intro level s hy hL8 hs hs4
  let L := Real.log level
  let S := iwaniecPrimeReciprocalWeightedRealInterval (iwaniecReciprocalLogConstantWeight L)
    (Real.exp (L / 4)) (Real.exp (L / s))
  let T := iwaniecPrimeLogReciprocalRealInterval (Real.exp (L / 4)) (Real.exp (L / s))
  have hL : 0 < L := Real.log_pos hy
  have hs0 : 0 < s := by linarith
  have hc := hcor L s 4 hs hs4 (by dsimp [L]; linarith)
  norm_num only [show (4 : Real) - 1 = 3 by norm_num] at hc
  have hlow : 2 ≤ Real.exp (L / 4) :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by dsimp [L]; linarith))
  have horder : Real.exp (L / 4) ≤ Real.exp (L / s) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hs0 hs4)
  have ht := hlemma (Real.exp (L / 4)) (Real.exp (L / s)) hlow horder
  rw [Real.log_exp, Real.log_exp] at ht
  have htmain : (L / 4)⁻¹ - (L / s)⁻¹ = (4 - s) / L := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [htmain] at ht
  have hsplit : iwaniecPaperD2ClosedOuterMain level s - iwaniecGTwo s / Real.log level =
      3 * (S - Real.log (3 / (s - 1)) * L⁻¹) - (T - (4 - s) / L) := by
    rw [iwaniecPaperD2_closed_main_split (zero_lt_one.trans hy) s, iwaniecGTwo_eq hs hs4]
    dsimp [S, T, L]
    ring
  rw [hsplit]
  calc
    _ ≤ |3 * (S - Real.log (3 / (s - 1)) * L⁻¹)| + |T - (4 - s) / L| := abs_sub _ _
    _ ≤ 3 * (A * Real.exp (-Real.sqrt (L / 4))) + B * Real.exp (-Real.sqrt (L / 4)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : Real) < 3)]
      exact add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) ht
    _ = _ := by dsimp [L]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma16High -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniec_log_eight_implies_sixtyfour {level : Real} (hy : 0 < level)
    (hL : 8 ≤ Real.log level) : 64 ≤ level := by
  have hlog2 := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
  have hlog64 : Real.log (64 : Real) = 6 * Real.log 2 := by
    rw [show (64 : Real) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have hh : Real.log (64 : Real) ≤ Real.log level := by rw [hlog64]; linarith
  have he := Real.exp_le_exp.mpr hh
  rwa [Real.exp_log (by norm_num : (0 : Real) < 64), Real.exp_log hy] at he

/-- Lemma 16 on its large-level range, consuming the actual summed
errors and the exact outer endpoint correction. -/
theorem exists_iwaniecLemma16_high_constant :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 1 < level → 8 ≤ Real.log level → 2 ≤ s → s ≤ 4 →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s ≤
        iwaniecGTwo s / Real.log level + C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨A, hA, hsum⟩ := exists_iwaniecPaperD2_outer_main_error
  obtain ⟨B, hB, hmain⟩ := exists_iwaniecPaperD2_closed_outer_error
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro level s hy hL hs hs4
  have hy64 := iwaniec_log_eight_implies_sixtyfour (zero_lt_one.trans hy) hL
  have herr := (le_abs_self (Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s -
    iwaniecPaperD2OuterMain level s)).trans (hsum level s hy64 hs)
  have hout := iwaniecPaperD2_outer_main_le_closed hy hs
  have hclosed := (le_abs_self (iwaniecPaperD2ClosedOuterMain level s - iwaniecGTwo s / Real.log level)).trans
    (hmain level s hy hL hs hs4)
  have hdecay : Real.exp (-Real.sqrt (Real.log level / 4)) ≤ Real.exp (-Real.sqrt (Real.log level / 6)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply Real.sqrt_le_sqrt
    linarith [Real.log_pos hy]
  have hclosed' := hclosed.trans (mul_le_mul_of_nonneg_left hdecay hB.le)
  nlinarith only [herr, hout, hclosed']

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma16Initial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecLemma16InitialMass : Real :=
  ∑ p ∈ iwaniecStrictPrimePool (Real.exp 4), (p : Real)⁻¹

theorem iwaniecPaperD2_le_pair_mass (level s : Real) :
    iwaniecPaperD2 level s ≤ iwaniecPaperD2PairMass level s := by
  rw [iwaniecPaperD2_eq_mass_carrier]
  unfold iwaniecPaperD2PairMass
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro q hq
  exact div_le_div_of_nonneg_right (iwaniecPaperR_le_one (q : Real))
    (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q))

/-- The bounded initial level range is handled on one actual finite
prime pool. No asymptotic assertion is extended across small y by fiat. -/
theorem iwaniecPaperD2_initial_bound {level s : Real} (hy : 1 < level)
    (hL : Real.log level ≤ 8) (hs : 2 ≤ s) :
    iwaniecPaperD2 level s ≤ iwaniecLemma16InitialMass ^ 2 := by
  let P := iwaniecStrictPrimePool (Real.exp 4)
  have hcutoff : Real.exp (Real.log level / s) ≤ Real.exp 4 := by
    apply Real.exp_le_exp.mpr
    have hh := div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num : (0 : Real) < 2) hs
    linarith
  have houtSub : iwaniecPaperD2OuterBand level s ⊆ P := by
    intro p hp
    obtain ⟨hpPrime, hpLt⟩ := mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hp).1
    exact mem_iwaniecStrictPrimePool.mpr ⟨hpPrime, hpLt.trans_le hcutoff⟩
  have hinSub : ∀ p ∈ iwaniecPaperD2OuterBand level s, iwaniecPaperD2InnerPool level p ⊆ P := by
    intro p hp q hq
    have hpP := (mem_iwaniecStrictPrimePool.mp (houtSub hp)).2
    obtain ⟨hqPrime, hqp⟩ := mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hq).1
    exact mem_iwaniecStrictPrimePool.mpr ⟨hqPrime, hqp.trans hpP⟩
  have hnonneg : 0 ≤ iwaniecLemma16InitialMass :=
    Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hout : (∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹) ≤ iwaniecLemma16InitialMass := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Nat => (p : Real)⁻¹) houtSub
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hin : ∀ p ∈ iwaniecPaperD2OuterBand level s,
      (∑ q ∈ iwaniecPaperD2InnerPool level p, (q : Real)⁻¹) ≤ iwaniecLemma16InitialMass := by
    intro p hp
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : Nat => (q : Real)⁻¹) (hinSub p hp)
      (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
  apply (iwaniecPaperD2_le_pair_mass level s).trans
  rw [iwaniecPaperD2PairMass_eq_iterated]
  calc
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹ * iwaniecLemma16InitialMass := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hin p hp) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹) * iwaniecLemma16InitialMass := by
      rw [Finset.sum_mul]
    _ ≤ iwaniecLemma16InitialMass * iwaniecLemma16InitialMass :=
      mul_le_mul_of_nonneg_right hout hnonneg
    _ = _ := by ring

theorem exists_iwaniecLemma16_initial_constant :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 1 < level → Real.log level ≤ 8 → 2 ≤ s →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s ≤
        iwaniecGTwo s / Real.log level + C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  let M := Real.exp Real.eulerMascheroniConstant * iwaniecLemma16InitialMass ^ 2 + 1
  let E₀ := Real.exp (-Real.sqrt (8 / 6 : Real))
  let C := M / E₀
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := div_pos hM (Real.exp_pos _)
  refine ⟨C, hC, ?_⟩
  intro level s hy hL hs
  have hb := mul_le_mul_of_nonneg_left (iwaniecPaperD2_initial_bound hy hL hs)
    (Real.exp_pos Real.eulerMascheroniConstant).le
  have he : E₀ ≤ Real.exp (-Real.sqrt (Real.log level / 6)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.sqrt_le_sqrt (by linarith : Real.log level / 6 ≤ 8 / 6))
  have hfloor : M = C * E₀ := by
    have hEne : E₀ ≠ 0 := (Real.exp_pos _).ne'
    dsimp [C]
    rw [div_mul_cancel₀ _ hEne]
  have hm : Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s ≤ M := by
    dsimp [M]
    linarith
  have hc := mul_le_mul_of_nonneg_left he hC.le
  rw [← hfloor] at hc
  have hmain : 0 ≤ iwaniecGTwo s / Real.log level :=
    div_nonneg (iwaniecGTwo_nonneg_of_two_le hs) (Real.log_pos hy).le
  exact (hm.trans hc).trans (by linarith)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma16 -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Iwaniec 1971, Lemma 16, on the literal domain of the even d₂ mass.
The absolute fixedValue precedes y and s. The actual double prime sum,
strict prime cutoffs, all y>1, and the source error exponent are retained. -/
theorem exists_iwaniecLemma16_constant :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 1 < level → 2 ≤ s →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s <
        iwaniecGTwo s / Real.log level + C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨A, hA, hhigh⟩ := exists_iwaniecLemma16_high_constant
  obtain ⟨B, hB, hinitial⟩ := exists_iwaniecLemma16_initial_constant
  let C := A + B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro level s hy hs
  by_cases hs4 : s ≤ 4
  · by_cases hL8 : 8 ≤ Real.log level
    · have hh := hhigh level s hy hL8 hs hs4
      have hAC : A < C := by dsimp [C]; linarith
      have hgain := mul_lt_mul_of_pos_right hAC (Real.exp_pos (-Real.sqrt (Real.log level / 6)))
      linarith only [hh, hgain]
    · have hh := hinitial level s hy (le_of_not_ge hL8) hs
      have hBC : B < C := by dsimp [C]; linarith
      have hgain := mul_lt_mul_of_pos_right hBC (Real.exp_pos (-Real.sqrt (Real.log level / 6)))
      linarith only [hh, hgain]
  · have hfour : 4 ≤ s := (lt_of_not_ge hs4).le
    simp only [iwaniecPaperD2_eq_zero_of_four_le hy hfour, iwaniecGTwo_eq_zero_of_four_le hfour,
      mul_zero, zero_div, zero_add]
    exact mul_pos hC (Real.exp_pos _)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperStoppedBase -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperStoppedLayer_one_odd (level z : Real) :
    iwaniecPaperStoppedLayer 1 level z 1 = ∑ p ∈ iwaniecStrictPrimePool z,
      if level ≤ (p : Real) ^ 3 then iwaniecPaperR (p : Real) / p else 0 := by
  classical
  rw [show (1 : Nat) = 0 + 1 by rfl, iwaniecPaperStoppedLayer_first_prime]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hf : level ≤ (p : Real) ^ 3
  · have hn : ¬(p : Real) ^ 3 < level := not_lt.mpr hf
    norm_num [hf, hn] <;> ring
  · have hl : (p : Real) ^ 3 < level := lt_of_not_ge hf
    norm_num [hf, hl] <;> ring

/-- The new exact layer is the previously proved literal d₂ sum,
not a second independent model of that base case. -/
theorem iwaniecPaperStoppedLayer_two_eq_d2 (level z : Real) :
    iwaniecPaperStoppedLayer 0 level z 2 = iwaniecPaperD2At level z := by
  classical
  have hevenZero : Even (0 : Nat) := ⟨0, rfl⟩
  rw [show (2 : Nat) = 1 + 1 by rfl, iwaniecPaperStoppedLayer_first_prime]
  norm_num only [hevenZero, true_or, if_true, zero_add]
  unfold iwaniecPaperD2At
  apply Finset.sum_congr rfl
  intro p hp
  rw [iwaniecPaperStoppedLayer_one_odd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hf : level / p ≤ (q : Real) ^ 3
  · rw [if_pos hf, if_pos hf]
    ring
  · rw [if_neg hf, if_neg hf, mul_zero]

theorem iwaniecPaperStoppedPartial_two_eq_d2 (level z : Real) :
    iwaniecPaperStoppedPartial 0 level z 2 = iwaniecPaperD2At level z := by
  have hl1 : iwaniecPaperStoppedLayer 0 level z 1 = 0 :=
    iwaniecPaperStoppedLayer_parity 0 level z 1 (by decide)
  have hp1 : iwaniecPaperStoppedPartial 0 level z 1 = 0 := by
    have hh := iwaniecPaperStoppedPartial_succ 0 level z 0
    simpa only [iwaniecPaperStoppedPartial_zero, hl1, zero_add] using hh
  have hh := iwaniecPaperStoppedPartial_succ 0 level z 1
  rw [hp1, zero_add] at hh
  exact hh.trans (iwaniecPaperStoppedLayer_two_eq_d2 level z)

/-- Consume the existing unconditional Lemma 16 as the base estimate
for the cumulative stopped mass now connected to the original main term. -/
theorem exists_iwaniecPaperStoppedPartial_two_bound :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 1 < level → 2 ≤ s →
      Real.exp Real.eulerMascheroniConstant *
        iwaniecPaperStoppedPartial 0 level (Real.exp (Real.log level / s)) 2 <
      iwaniecGTwo s / Real.log level + C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨C, hC, hbase⟩ := exists_iwaniecLemma16_constant
  refine ⟨C, hC, ?_⟩
  intro level s hy hs
  rw [iwaniecPaperStoppedPartial_two_eq_d2]
  exact hbase level s hy hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperDQ -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The paper's stopped d-rank mass. Odd ranks use exactly the stated
fixedValue extension below s=3; ranks 0 and 1 are zero padding on y>1. -/
def iwaniecPaperD (rank : Nat) (level s : Real) : Real :=
  iwaniecPaperStoppedLayer (if Even rank then 0 else 1) level
    (Real.exp (Real.log level / (if Even rank then s else max 3 s))) rank

/-- The finite sum of d-masses with the same parity as the terminal
rank. The zero ranks 0 and 1 are verified below, not charged as units. -/
def iwaniecPaperQ (rank : Nat) (level s : Real) : Real :=
  ∑ k ∈ Finset.range (rank + 1), if (Even k ↔ Even rank) then iwaniecPaperD k level s else 0

@[simp] theorem iwaniecPaperD_zero (level s : Real) : iwaniecPaperD 0 level s = 0 := by
  unfold iwaniecPaperD
  exact iwaniecPaperStoppedLayer_zero _ _ _

theorem iwaniecPaperD_nonneg (rank : Nat) (level s : Real) : 0 ≤ iwaniecPaperD rank level s :=
  iwaniecPaperStoppedLayer_nonneg _ _ _ _

theorem iwaniecPaperD_one {level : Real} (hy : 1 < level) (s : Real) :
    iwaniecPaperD 1 level s = 0 := by
  classical
  have hodd : ¬Even (1 : Nat) := by decide
  simp only [iwaniecPaperD, if_neg hodd]
  rw [iwaniecPaperStoppedLayer_one_odd]
  apply Finset.sum_eq_zero
  intro p hp
  have hcutoff : Real.exp (Real.log level / max 3 s) ≤ Real.exp (Real.log level / 3) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num) (le_max_left 3 s))
  have hplt := (mem_iwaniecStrictPrimePool.mp hp).2.trans_le hcutoff
  have hcube := pow_lt_pow_left₀ hplt (Nat.cast_nonneg p : (0 : Real) ≤ p) (by norm_num : (3 : Nat) ≠ 0)
  rw [iwaniec_exp_log_third_cube (zero_lt_one.trans hy)] at hcube
  rw [if_neg (not_le.mpr hcube)]

theorem iwaniecPaperD_two_eq_d2 (level s : Real) : iwaniecPaperD 2 level s = iwaniecPaperD2 level s := by
  have he : Even (2 : Nat) := ⟨1, rfl⟩
  simp only [iwaniecPaperD, if_pos he, iwaniecPaperStoppedLayer_two_eq_d2, iwaniecPaperD2]

theorem iwaniecPaperD_odd_initial {rank : Nat} (hr : ¬Even rank) (level : Real) {s : Real}
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) : iwaniecPaperD rank level s = iwaniecPaperD rank level 3 := by
  simp only [iwaniecPaperD, if_neg hr, max_eq_left hs3, max_self]

theorem iwaniecPaperQ_nonneg (rank : Nat) (level s : Real) : 0 ≤ iwaniecPaperQ rank level s := by
  unfold iwaniecPaperQ
  apply Finset.sum_nonneg
  intro k hk
  split
  · exact iwaniecPaperD_nonneg k level s
  · exact le_rfl

@[simp] theorem iwaniecPaperQ_zero (level s : Real) : iwaniecPaperQ 0 level s = 0 := by
  simp [iwaniecPaperQ]

theorem iwaniecPaperQ_one {level : Real} (hy : 1 < level) (s : Real) : iwaniecPaperQ 1 level s = 0 := by
  norm_num [iwaniecPaperQ, Finset.sum_range_succ, iwaniecPaperD_one hy s]

theorem iwaniecPaperQ_two_eq_d2 (level s : Real) : iwaniecPaperQ 2 level s = iwaniecPaperD2 level s := by
  norm_num [iwaniecPaperQ, Finset.sum_range_succ, iwaniecPaperD_two_eq_d2]

/-- The even Q sum is precisely the cumulative stopped mass on the
original complete prime pool; off-parity layers vanish by a proved result. -/
theorem iwaniecPaperQ_even_eq_partial {rank : Nat} (hr : Even rank) (level s : Real) :
    iwaniecPaperQ rank level s =
      iwaniecPaperStoppedPartial 0 level (Real.exp (Real.log level / s)) rank := by
  classical
  rw [iwaniecPaperQ, iwaniecPaperStoppedPartial_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases he : Even k
  · have hiff : Even k ↔ Even rank := ⟨fun _ => hr, fun _ => he⟩
    simp only [if_pos hiff, iwaniecPaperD, if_pos he]
  · have hn : ¬(Even k ↔ Even rank) := fun hh => he (hh.mpr hr)
    rw [if_neg hn]
    exact (iwaniecPaperStoppedLayer_parity 0 level (Real.exp (Real.log level / s)) k (by simpa using he)).symm

/-- Odd Q uses the original fixedValue extension. The potential first
failure at rank one has already been proved zero on y>1. -/
theorem iwaniecPaperQ_odd_eq_partial {rank : Nat} (hr : ¬Even rank) (level s : Real) :
    iwaniecPaperQ rank level s =
      iwaniecPaperStoppedPartial 1 level (Real.exp (Real.log level / max 3 s)) rank := by
  classical
  rw [iwaniecPaperQ, iwaniecPaperStoppedPartial_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases he : Even k
  · have hn : ¬(Even k ↔ Even rank) := fun hh => hr (hh.mp he)
    rw [if_neg hn]
    have hp : ¬Even (1 + k) := by
      intro hh
      obtain ⟨a, ha⟩ := he
      obtain ⟨b, hb⟩ := hh
      omega
    exact (iwaniecPaperStoppedLayer_parity 1 level (Real.exp (Real.log level / max 3 s)) k hp).symm
  · have hiff : Even k ↔ Even rank := ⟨fun hh => (he hh).elim, fun hh => (hr hh).elim⟩
    simp only [if_pos hiff, iwaniecPaperD, if_neg he]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQSource -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperQ_even_succ (n : Nat) (level s : Real) :
    iwaniecPaperQ (2 * n + 2) level s =
      iwaniecPaperQ (2 * n) level s + iwaniecPaperD (2 * n + 2) level s := by
  classical
  have he : Even (2 * n) := ⟨n, by omega⟩
  have he2 : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have ho : ¬Even (2 * n + 1) := by
    simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  unfold iwaniecPaperQ
  simp only [he, he2, iff_true]
  conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [he2, ho, if_false, if_true, add_zero]

theorem iwaniecPaperQ_odd_succ (n : Nat) (level s : Real) :
    iwaniecPaperQ (2 * n + 3) level s =
      iwaniecPaperQ (2 * n + 1) level s + iwaniecPaperD (2 * n + 3) level s := by
  classical
  have ho1 : ¬Even (2 * n + 1) := by
    simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  have ho3 : ¬Even (2 * n + 3) := by
    simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  have he2 : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  unfold iwaniecPaperQ
  simp only [ho1, ho3, iff_false]
  conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp [he2, ho3]

/-- The literal even finite sum on printed page 22. -/
theorem iwaniecPaperQ_even_source_sum (n : Nat) (level s : Real) :
    iwaniecPaperQ (2 * n) level s =
      ∑ i ∈ Finset.range n, iwaniecPaperD (2 * i + 2) level s := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hn, iwaniecPaperQ_even_succ, Finset.sum_range_succ, ih]

/-- The literal odd finite sum; the apparent rank-one padding is
removed by its proved vanishing on the paper's positive level domain. -/
theorem iwaniecPaperQ_odd_source_sum (n : Nat) {level : Real} (hy : 1 < level) (s : Real) :
    iwaniecPaperQ (2 * n + 1) level s =
      ∑ i ∈ Finset.range n, iwaniecPaperD (2 * i + 3) level s := by
  induction n with
  | zero => simp [iwaniecPaperQ_one hy s]
  | succ n ih =>
      have hn : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [hn, iwaniecPaperQ_odd_succ, Finset.sum_range_succ, ih]

theorem iwaniecPaperQ_odd_initial {rank : Nat} (hr : ¬Even rank) (level : Real) {s : Real}
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) : iwaniecPaperQ rank level s = iwaniecPaperQ rank level 3 := by
  rw [iwaniecPaperQ_odd_eq_partial hr, iwaniecPaperQ_odd_eq_partial hr]
  simp only [max_eq_left hs3, max_self]

/-- Consume the paper's Q_(2r) in the original finite weighted main
term, with the successful depth-2r tail explicitly retained. -/
theorem iwaniecCubicWeightedMainExpansion_paperQ {r y : Nat} (hr : 0 < r) (s : Real) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / s))) =
      iwaniecPaperR (Real.exp (Real.log (y : Real) / s)) - iwaniecPaperQ (2 * r) y s -
        iwaniecSurvivalLayer (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
          (iwaniecDescendingFactors (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / s)))) (2 * r) := by
  have he : Even (2 * r) := ⟨r, by omega⟩
  rw [iwaniecPaperQ_even_eq_partial he]
  exact iwaniecCubicWeightedMainExpansion_stopped_partial hr _

theorem iwaniecCubicWeightedMainExpansion_paperQ_no_tail {r y : Nat} (hr : 0 < r) (s : Real)
    (hcard : (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / s))).card < 2 * r) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / s))) =
      iwaniecPaperR (Real.exp (Real.log (y : Real) / s)) - iwaniecPaperQ (2 * r) y s := by
  have he : Even (2 * r) := ⟨r, by omega⟩
  rw [iwaniecPaperQ_even_eq_partial he]
  exact iwaniecCubicWeightedMainExpansion_stopped_partial_no_tail hr _ hcard

theorem exists_iwaniecPaperQ_two_bound :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 1 < level → 2 ≤ s →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ 2 level s <
        iwaniecGTwo s / Real.log level + C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨C, hC, hbase⟩ := exists_iwaniecLemma16_constant
  refine ⟨C, hC, ?_⟩
  intro level s hy hs
  rw [iwaniecPaperQ_two_eq_d2]
  exact hbase level s hy hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedPowerSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- If the complete prime cutoff cannot support the final failed
cubic product, the exact stopped layer is empty. -/
theorem iwaniecPaperStoppedLayer_eq_zero_of_power (k : Nat) (offset : Nat) (level z : Real)
    (hpower : z ^ (k + 2) ≤ level) : iwaniecPaperStoppedLayer offset level z k = 0 := by
  induction k generalizing offset level z with
  | zero => simp
  | succ k ih =>
      rw [iwaniecPaperStoppedLayer_first_prime]
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hpPrime, hpz⟩ := mem_iwaniecStrictPrimePool.mp hp
      have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
      have hstrict : (p : Real) ^ ((k + 1) + 2) < level :=
        (pow_lt_pow_left₀ hpz hp0.le (by omega)).trans_le hpower
      have hchild : (p : Real) ^ (k + 2) ≤ level / p := by
        apply (le_div_iff₀ hp0).mpr
        calc
          (p : Real) ^ (k + 2) * p = (p : Real) ^ ((k + 1) + 2) := by
            rw [← pow_succ] <;> congr 1 <;> omega
          _ ≤ level := hstrict.le
      by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
      · rw [if_pos hc, ih (offset + 1) (level / p) p hchild, mul_zero]
      · rw [if_neg hc]
        by_cases hk : k = 0
        · subst k
          exact (hc (Or.inr hstrict)).elim
        · rw [if_neg hk]

theorem iwaniecPaperStoppedLayer_child_zero_below (k offset : Nat) (level : Real) {p : Nat}
    (hp : 0 < p) (hpower : (p : Real) ^ (k + 3) ≤ level) :
    iwaniecPaperStoppedLayer offset (level / p) p k = 0 := by
  apply iwaniecPaperStoppedLayer_eq_zero_of_power
  have hp0 : (0 : Real) < p := by exact_mod_cast hp
  apply (le_div_iff₀ hp0).mpr
  calc
    (p : Real) ^ (k + 2) * p = (p : Real) ^ (k + 3) := by rw [← pow_succ]
    _ ≤ level := hpower

/-- Removing first primes below the polynomial cutoff is an exact
zero-term removal; both child and immediate-failure branches are retained. -/
theorem iwaniecPaperStoppedLayer_first_prime_power_band (offset : Nat) (level z : Real) (k : Nat) :
    iwaniecPaperStoppedLayer offset level z (k + 1) =
      ∑ p ∈ (iwaniecStrictPrimePool z).filter (fun p : Nat => level ≤ (p : Real) ^ (k + 3)),
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecPaperStoppedLayer (offset + 1) (level / p) p k
        else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0 := by
  classical
  rw [iwaniecPaperStoppedLayer_first_prime, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hband : level ≤ (p : Real) ^ (k + 3)
  · rw [if_pos hband]
  · rw [if_neg hband]
    have hsmall : (p : Real) ^ (k + 3) < level := lt_of_not_ge hband
    have hp0 := (mem_iwaniecStrictPrimePool.mp hp).1.pos
    by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
    · rw [if_pos hc, iwaniecPaperStoppedLayer_child_zero_below k (offset + 1) level hp0 hsmall.le, mul_zero]
    · rw [if_neg hc]
      by_cases hk : k = 0
      · subst k
        exact (hc (Or.inr hsmall)).elim
      · rw [if_neg hk]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedCubicCap -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecStrictPrimePool_cubic_filter {level : Real} (hy : 0 < level) (z : Real) :
    (iwaniecStrictPrimePool z).filter (fun p : Nat => (p : Real) ^ 3 < level) =
      iwaniecStrictPrimePool (min z (Real.exp (Real.log level / 3))) := by
  classical
  ext p
  have hc : (p : Real) ^ 3 < level ↔ (p : Real) < Real.exp (Real.log level / 3) := by
    simpa only [not_le] using not_congr (iwaniec_cube_root_band_iff hy p)
  simp only [Finset.mem_filter, mem_iwaniecStrictPrimePool, lt_min_iff, hc]
  tauto

/-- Every higher odd-offset layer ignores first primes failing the
initial cubic test. The statement deliberately excludes the rank-one layer. -/
theorem iwaniecPaperStoppedLayer_odd_cubic_cap {level : Real} (hy : 0 < level) (z : Real) (k : Nat) :
    iwaniecPaperStoppedLayer 1 level z (k + 2) =
      iwaniecPaperStoppedLayer 1 level (min z (Real.exp (Real.log level / 3))) (k + 2) := by
  classical
  have hodd : ¬Even (1 : Nat) := by decide
  have hk : k + 1 ≠ 0 := by omega
  have hks : k + 2 = (k + 1) + 1 := by omega
  rw [hks, iwaniecPaperStoppedLayer_first_prime 1 level z (k + 1),
    iwaniecPaperStoppedLayer_first_prime 1 level (min z (Real.exp (Real.log level / 3))) (k + 1)]
  simp only [hodd, false_or, if_neg hk]
  conv_lhs => rw [← Finset.sum_filter]
  rw [iwaniecStrictPrimePool_cubic_filter hy z]
  apply Finset.sum_congr rfl
  intro p hp
  have hfilter : p ∈ (iwaniecStrictPrimePool z).filter (fun p : Nat => (p : Real) ^ 3 < level) := by
    rwa [iwaniecStrictPrimePool_cubic_filter hy z]
  rw [if_pos (Finset.mem_filter.mp hfilter).2]

theorem iwaniecPaperStoppedLayer_one_cubic_cap {level : Real} (hy : 0 < level) (z : Real) :
    iwaniecPaperStoppedLayer 1 level (min z (Real.exp (Real.log level / 3))) 1 = 0 := by
  classical
  rw [iwaniecPaperStoppedLayer_one_odd]
  apply Finset.sum_eq_zero
  intro p hp
  have hfilter : p ∈ (iwaniecStrictPrimePool z).filter (fun p : Nat => (p : Real) ^ 3 < level) := by
    rwa [iwaniecStrictPrimePool_cubic_filter hy z]
  rw [if_neg (not_le.mpr (Finset.mem_filter.mp hfilter).2)]

theorem iwaniecPaperStoppedPartial_add_two (offset : Nat) (level z : Real) (depth : Nat) :
    iwaniecPaperStoppedPartial (offset + 2) level z depth = iwaniecPaperStoppedPartial offset level z depth := by
  rw [iwaniecPaperStoppedPartial_eq_sum, iwaniecPaperStoppedPartial_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact iwaniecPaperStoppedLayer_add_two offset level z k

/-- The removed rank-one failure is explicit. In the even Q recursion
its outer aggregate will be exactly d2. -/
theorem iwaniecPaperStoppedPartial_odd_cubic_cap {level : Real} (hy : 0 < level) (z : Real) (depth : Nat) :
    iwaniecPaperStoppedPartial 1 level z (depth + 1) = iwaniecPaperStoppedLayer 1 level z 1 +
      iwaniecPaperStoppedPartial 1 level (min z (Real.exp (Real.log level / 3))) (depth + 1) := by
  have hcap1 : iwaniecPaperStoppedPartial 1 level (min z (Real.exp (Real.log level / 3))) 1 = 0 := by
    have hh := iwaniecPaperStoppedPartial_succ 1 level (min z (Real.exp (Real.log level / 3))) 0
    simpa only [iwaniecPaperStoppedPartial_zero, iwaniecPaperStoppedLayer_one_cubic_cap hy z, zero_add] using hh
  induction depth with
  | zero =>
      rw [iwaniecPaperStoppedPartial_succ, iwaniecPaperStoppedPartial_zero, hcap1, zero_add, add_zero]
  | succ depth ih =>
      rw [iwaniecPaperStoppedPartial_succ 1 level z (depth + 1),
        iwaniecPaperStoppedPartial_succ 1 level (min z (Real.exp (Real.log level / 3))) (depth + 1),
        ih, iwaniecPaperStoppedLayer_odd_cubic_cap hy z depth]
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedParameterTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperOddCutoff_eq_min {level s : Real} (hy : 1 < level) (hs : 0 < s) :
    Real.exp (Real.log level / max 3 s) =
      min (Real.exp (Real.log level / s)) (Real.exp (Real.log level / 3)) := by
  by_cases hs3 : s ≤ 3
  · have horder := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_pos hy).le hs hs3)
    rw [max_eq_left hs3, min_eq_right horder]
  · have h3s : 3 ≤ s := (lt_of_not_ge hs3).le
    have horder := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num : (0 : Real) < 3) h3s)
    rw [max_eq_right h3s, min_eq_left horder]

theorem iwaniecStopped_logRatio_cutoff {level z : Real} (hy : 1 < level) (hz : 1 < z) :
    Real.exp (Real.log level / (Real.log level / Real.log z)) = z := by
  have hL : Real.log level ≠ 0 := (Real.log_pos hy).ne'
  have hZ : Real.log z ≠ 0 := (Real.log_pos hz).ne'
  have hquot : Real.log level / (Real.log level / Real.log z) = Real.log z := by field_simp [hL, hZ]
  rw [hquot, Real.exp_log (zero_lt_one.trans hz)]

theorem iwaniecPaperD_even_logRatio {rank : Nat} (hr : Even rank) {level z : Real}
    (hy : 1 < level) (hz : 1 < z) :
    iwaniecPaperD rank level (Real.log level / Real.log z) = iwaniecPaperStoppedLayer 0 level z rank := by
  simp only [iwaniecPaperD, if_pos hr]
  rw [iwaniecStopped_logRatio_cutoff hy hz]

theorem iwaniecPaperD_odd_logRatio {rank : Nat} (hr : ¬Even rank) {level z : Real}
    (hy : 1 < level) (hz : 1 < z) :
    iwaniecPaperD rank level (Real.log level / Real.log z) =
      iwaniecPaperStoppedLayer 1 level (min z (Real.exp (Real.log level / 3))) rank := by
  simp only [iwaniecPaperD, if_neg hr]
  rw [iwaniecPaperOddCutoff_eq_min hy (div_pos (Real.log_pos hy) (Real.log_pos hz)),
    iwaniecStopped_logRatio_cutoff hy hz]

theorem iwaniecPaperQ_even_logRatio {rank : Nat} (hr : Even rank) {level z : Real}
    (hy : 1 < level) (hz : 1 < z) :
    iwaniecPaperQ rank level (Real.log level / Real.log z) = iwaniecPaperStoppedPartial 0 level z rank := by
  rw [iwaniecPaperQ_even_eq_partial hr, iwaniecStopped_logRatio_cutoff hy hz]

theorem iwaniecPaperQ_odd_logRatio {rank : Nat} (hr : ¬Even rank) {level z : Real}
    (hy : 1 < level) (hz : 1 < z) :
    iwaniecPaperQ rank level (Real.log level / Real.log z) =
      iwaniecPaperStoppedPartial 1 level (min z (Real.exp (Real.log level / 3))) rank := by
  rw [iwaniecPaperQ_odd_eq_partial hr,
    iwaniecPaperOddCutoff_eq_min hy (div_pos (Real.log_pos hy) (Real.log_pos hz)),
    iwaniecStopped_logRatio_cutoff hy hz]

/-- The actual first-prime pool supplies both the child level domain
and the strict parent-to-child parameter inequality. -/
theorem iwaniecStoppedChild_domain {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) {p : Nat}
    (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) :
    1 < level / p ∧ s - 1 < Real.log level / Real.log (p : Real) - 1 := by
  obtain ⟨hpPrime, hpLt⟩ := mem_iwaniecStrictPrimePool.mp hp
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hp1 : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
  have hs0 : 0 < s := by linarith
  have hchild : 1 < level / p := (one_lt_div hp0).mpr (hpLt.trans_le (iwaniecPaperCutoff_le_level hy hs))
  have hlog := Real.log_lt_log hp0 hpLt
  rw [Real.log_exp] at hlog
  have hprod := (lt_div_iff₀ hs0).mp hlog
  have ht : s < Real.log level / Real.log (p : Real) :=
    (lt_div_iff₀ (Real.log_pos hp1)).mpr (by nlinarith only [hprod])
  exact ⟨hchild, by linarith only [ht]⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperABandRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecStrictPrimeBand (lower upper : Real) : Finset Nat :=
  (iwaniecStrictPrimePool upper).filter (fun p => lower ≤ (p : Real))

theorem iwaniecStrictPrimePool_mono {lower upper : Real} (h : lower ≤ upper) :
    iwaniecStrictPrimePool lower ⊆ iwaniecStrictPrimePool upper := by
  intro p hp
  obtain ⟨hprime, hlt⟩ := mem_iwaniecStrictPrimePool.mp hp
  exact mem_iwaniecStrictPrimePool.mpr ⟨hprime, hlt.trans_le h⟩

theorem iwaniecStrictPrimePool_sdiff_eq_band (lower upper : Real) :
    iwaniecStrictPrimePool upper \ iwaniecStrictPrimePool lower =
      iwaniecStrictPrimeBand lower upper := by
  ext p
  simp only [Finset.mem_sdiff, mem_iwaniecStrictPrimePool,
    iwaniecStrictPrimeBand, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hprime, hupper⟩, hnot⟩
    refine ⟨⟨hprime, hupper⟩, ?_⟩
    by_contra h
    exact hnot ⟨hprime, lt_of_not_ge h⟩
  · rintro ⟨⟨hprime, hupper⟩, hlower⟩
    exact ⟨⟨hprime, hupper⟩, fun h => (not_lt.mpr hlower) h.2⟩

theorem iwaniecStrictPrimePool_sum_split
    (weight : Nat → Nat) {lower upper : Real} (h : lower ≤ upper) :
    (∑ p ∈ iwaniecStrictPrimePool upper, weight p) =
      (∑ p ∈ iwaniecStrictPrimePool lower, weight p) +
        ∑ p ∈ iwaniecStrictPrimeBand lower upper, weight p := by
  have hsum := Finset.sum_sdiff (f := weight) (iwaniecStrictPrimePool_mono h)
  rw [iwaniecStrictPrimePool_sdiff_eq_band] at hsum
  omega

theorem iwaniecPaperCutoff_antitone
    {level s S : Real} (hlevel : 1 < level) (hs : 0 < s) (hsS : s ≤ S) :
    Real.exp (Real.log level / S) ≤ Real.exp (Real.log level / s) := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (Real.log_pos hlevel).le hs hsS

/-- Exact finite band recursion used at the start of the proof of Theorem 5.
The empty tuple appears in both cutoffs, so it cancels identically here. -/
theorem iwaniecPaperA_odd_band_recursion
    (r : Nat) {level s S : Real}
    (hlevel : 1 < level) (hs : 2 ≤ s) (hsS : s ≤ S) :
    iwaniecPaperA (2 * r + 1) level s =
      iwaniecPaperA (2 * r + 1) level S +
        ∑ p ∈ iwaniecStrictPrimeBand
          (Real.exp (Real.log level / S)) (Real.exp (Real.log level / s)),
          iwaniecPaperA (2 * r) (level / p) (Real.log level / Real.log p - 1) := by
  have hleft := iwaniecPaperA_odd_recursion r hlevel hs
  have hright := iwaniecPaperA_odd_recursion r hlevel (hs.trans hsS)
  have hsplit := iwaniecStrictPrimePool_sum_split
    (fun p => iwaniecPaperA (2 * r) (level / p) (Real.log level / Real.log p - 1))
    (iwaniecPaperCutoff_antitone hlevel (by linarith) hsS)

  omega

theorem iwaniecPaperA_even_band_recursion
    (r : Nat) {level s S : Real}
    (hlevel : 1 < level) (hs : 3 ≤ s) (hsS : s ≤ S) :
    iwaniecPaperA (2 * r + 2) level s =
      iwaniecPaperA (2 * r + 2) level S +
        ∑ p ∈ iwaniecStrictPrimeBand
          (Real.exp (Real.log level / S)) (Real.exp (Real.log level / s)),
          iwaniecPaperA (2 * r + 1) (level / p) (Real.log level / Real.log p - 1) := by
  have hleft := iwaniecPaperA_even_recursion_with_unit r hlevel hs
  have hright := iwaniecPaperA_even_recursion_with_unit r hlevel (hs.trans hsS)
  have hsplit := iwaniecStrictPrimePool_sum_split
    (fun p => iwaniecPaperA (2 * r + 1) (level / p) (Real.log level / Real.log p - 1))
    (iwaniecPaperCutoff_antitone hlevel (by linarith) hsS)

  omega

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedRootSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniec_exp_log_div_nat_pow {level : Real} (hy : 0 < level) {m : Nat} (hm : 0 < m) :
    (Real.exp (Real.log level / (m : Real))) ^ m = level := by
  have hm0 : (m : Real) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  calc
    _ = Real.exp ((m : Real) * (Real.log level / (m : Real))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (Real.log level) := by congr 1; field_simp [hm0]
    _ = level := Real.exp_log hy

theorem iwaniec_nat_root_band_iff {level : Real} (hy : 0 < level) {m : Nat} (hm : 0 < m) (p : Nat) :
    level ≤ (p : Real) ^ m ↔ Real.exp (Real.log level / (m : Real)) ≤ (p : Real) := by
  have hroot := iwaniec_exp_log_div_nat_pow hy hm
  constructor
  · intro hh
    by_contra hn
    have hp := pow_lt_pow_left₀ (lt_of_not_ge hn) (Nat.cast_nonneg p : (0 : Real) ≤ p) (Nat.ne_of_gt hm)
    rw [hroot] at hp
    exact (not_lt_of_ge hh) hp
  · intro hh
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hh m
    rwa [hroot] at hp

theorem iwaniecPaperStoppedLayer_first_prime_root_band {level : Real} (hy : 0 < level)
    (offset : Nat) (z : Real) (k : Nat) :
    iwaniecPaperStoppedLayer offset level z (k + 1) =
      ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((k + 3 : Nat) : Real))) z,
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecPaperStoppedLayer (offset + 1) (level / p) p k
        else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0 := by
  classical
  rw [iwaniecPaperStoppedLayer_first_prime_power_band]
  apply Finset.sum_congr
  · ext p
    simp only [iwaniecStrictPrimeBand, Finset.mem_filter, iwaniec_nat_root_band_iff hy (by omega : 0 < k + 3) p]
  · intro p hp
    rfl

theorem iwaniecPaperStoppedLayer_zero_of_parameter (rank offset : Nat) {level s : Real}
    (hy : 1 < level) (hs : (rank : Real) + 2 ≤ s) :
    iwaniecPaperStoppedLayer offset level (Real.exp (Real.log level / s)) rank = 0 := by
  apply iwaniecPaperStoppedLayer_eq_zero_of_power
  have hs0 : 0 < s := by have hr0 : (0 : Real) ≤ rank := Nat.cast_nonneg rank; linarith
  have hsr : ((rank + 2 : Nat) : Real) ≤ s := by simpa only [Nat.cast_add, Nat.cast_ofNat] using hs
  calc
    _ = Real.exp (((rank + 2 : Nat) : Real) * (Real.log level / s)) := (Real.exp_nat_mul _ (rank + 2)).symm
    _ ≤ Real.exp (Real.log level) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ hs0]
      have hh := mul_le_mul_of_nonneg_right hsr (Real.log_pos hy).le
      nlinarith only [hh]
    _ = level := Real.exp_log (zero_lt_one.trans hy)

theorem iwaniecPaperD_zero_of_parameter (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : (rank : Real) + 2 ≤ s) : iwaniecPaperD rank level s = 0 := by
  unfold iwaniecPaperD
  by_cases hr : Even rank
  · simp only [if_pos hr]
    exact iwaniecPaperStoppedLayer_zero_of_parameter rank 0 hy hs
  · simp only [if_neg hr]
    exact iwaniecPaperStoppedLayer_zero_of_parameter rank 1 hy (hs.trans (le_max_right 3 s))

theorem iwaniecPaperQ_zero_of_parameter (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : (rank : Real) + 2 ≤ s) : iwaniecPaperQ rank level s = 0 := by
  unfold iwaniecPaperQ
  apply Finset.sum_eq_zero
  intro k hk
  have hkr : k ≤ rank := by have hh := Finset.mem_range.mp hk; omega
  have hkrR : (k : Real) ≤ rank := by exact_mod_cast hkr
  have hsk : (k : Real) + 2 ≤ s := by linarith
  split
  · exact iwaniecPaperD_zero_of_parameter k hy hsk
  · rfl

/-- A first prime below the paper's rank-dependent root gives a child
parameter beyond the entire support of the child d/Q mass. -/
theorem iwaniecStoppedChild_parameter_below_root (rank : Nat) {level : Real} (hy : 1 < level)
    {p : Nat} (hp : p.Prime)
    (hsmall : (p : Real) < Real.exp (Real.log level / ((rank + 3 : Nat) : Real))) :
    (rank : Real) + 2 ≤ Real.log level / Real.log (p : Real) - 1 := by
  have hp0 : (0 : Real) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hlog := Real.log_lt_log hp0 hsmall
  rw [Real.log_exp] at hlog
  have hden : (0 : Real) < (rank + 3 : Nat) := by positivity
  have hprod := (lt_div_iff₀ hden).mp hlog
  have ht : ((rank + 3 : Nat) : Real) < Real.log level / Real.log (p : Real) :=
    (lt_div_iff₀ (Real.log_pos hp1)).mpr (by nlinarith only [hprod])
  norm_num only [Nat.cast_add, Nat.cast_ofNat] at ht
  linarith only [ht]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperDRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Odd d recurrence before deletion of zero first-prime terms. -/
theorem iwaniecPaperD_odd_recursion_unbanded (n : Nat) {level s : Real}
    (hy : 1 < level) (hs : 3 ≤ s) :
    iwaniecPaperD (2 * n + 1) level s =
      ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperD (2 * n) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  classical
  have ho : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, by omega⟩
  have he : Even (2 * n) := ⟨n, by omega⟩
  conv_lhs => simp only [iwaniecPaperD, if_neg ho, max_eq_right hs]
  rw [iwaniecPaperStoppedLayer_first_prime 1 level _ (2 * n)]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hp1 : (1 : Real) < p := by exact_mod_cast hprime.one_lt
  have hchild := (iwaniecStoppedChild_domain hy (show 1 ≤ s by linarith) hp).1
  have hcube := iwaniecPaperCutoff_prime_cube_lt hy hs hp
  rw [if_pos (Or.inr hcube), iwaniecPaperStoppedLayer_add_two 0 (level / p) p (2 * n),
    ← iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hprime,
    iwaniecPaperD_even_logRatio he hchild hp1]
  ring

/-- The even recurrence applies to d4 and higher. The d2 base is not
silently replaced by a capped rank-one child. -/
theorem iwaniecPaperD_even_recursion_unbanded (n : Nat) (hn : 1 ≤ n) {level s : Real}
    (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperD (2 * n + 2) level s =
      ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperD (2 * n + 1) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  classical
  have he : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have ho : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, by omega⟩
  have he0 : Even (0 : Nat) := ⟨0, rfl⟩
  conv_lhs => simp only [iwaniecPaperD, if_pos he]
  rw [iwaniecPaperStoppedLayer_first_prime 0 level _ (2 * n + 1)]
  simp only [he0, true_or, if_true, zero_add]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hp1 : (1 : Real) < p := by exact_mod_cast hprime.one_lt
  have hchild := (iwaniecStoppedChild_domain hy (show 1 ≤ s by linarith) hp).1
  rw [← iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hprime,
    iwaniecPaperD_odd_logRatio ho hchild hp1]
  have hcap := iwaniecPaperStoppedLayer_odd_cubic_cap (zero_lt_one.trans hchild) (p : Real) (2 * n - 1)
  have hk : 2 * n - 1 + 2 = 2 * n + 1 := by omega
  rw [hk] at hcap
  rw [hcap]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperD2_eq_first_odd_failure (level z : Real) :
    iwaniecPaperD2At level z = ∑ p ∈ iwaniecStrictPrimePool z,
      (p : Real)⁻¹ * iwaniecPaperStoppedLayer 1 (level / p) p 1 := by
  have he0 : Even (0 : Nat) := ⟨0, rfl⟩
  have hh := iwaniecPaperStoppedLayer_first_prime 0 level z 1
  simpa only [show (1 : Nat) + 1 = 2 by rfl, iwaniecPaperStoppedLayer_two_eq_d2,
    he0, true_or, if_true, zero_add] using hh

theorem iwaniecPaperQ_odd_recursion_unbanded (n : Nat) {level s : Real}
    (hy : 1 < level) (hs : 3 ≤ s) :
    iwaniecPaperQ (2 * n + 1) level s =
      ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperQ (2 * n) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  classical
  have ho : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, by omega⟩
  have he : Even (2 * n) := ⟨n, by omega⟩
  rw [iwaniecPaperQ_odd_eq_partial ho, max_eq_right hs,
    iwaniecPaperStoppedPartial_first_prime 1 level _ (2 * n)]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hp1 : (1 : Real) < p := by exact_mod_cast hprime.one_lt
  have hchild := (iwaniecStoppedChild_domain hy (show 1 ≤ s by linarith) hp).1
  have hcube := iwaniecPaperCutoff_prime_cube_lt hy hs hp
  rw [if_pos (Or.inr hcube), iwaniecPaperStoppedPartial_add_two 0 (level / p) p (2 * n),
    ← iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hprime,
    iwaniecPaperQ_even_logRatio he hchild hp1]
  ring

/-- The even Q recurrence retains the exact d2 correction from the
uncapped child's first failure. This includes the base n=0. -/
theorem iwaniecPaperQ_even_recursion_unbanded (n : Nat) {level s : Real}
    (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperQ (2 * n + 2) level s =
      (∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperQ (2 * n + 1) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) +
      iwaniecPaperD2 level s := by
  classical
  have he : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have ho : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, by omega⟩
  have he0 : Even (0 : Nat) := ⟨0, rfl⟩
  rw [iwaniecPaperQ_even_eq_partial he,
    iwaniecPaperStoppedPartial_first_prime 0 level _ (2 * n + 1)]
  simp only [he0, true_or, if_true, zero_add]
  calc
    _ = ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        ((p : Real)⁻¹ * iwaniecPaperStoppedLayer 1 (level / p) p 1 +
          iwaniecPaperQ (2 * n + 1) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
      have hp1 : (1 : Real) < p := by exact_mod_cast hprime.one_lt
      have hchild := (iwaniecStoppedChild_domain hy (show 1 ≤ s by linarith) hp).1
      rw [iwaniecPaperStoppedPartial_odd_cubic_cap (zero_lt_one.trans hchild) (p : Real) (2 * n),
        ← iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hprime,
        iwaniecPaperQ_odd_logRatio ho hchild hp1]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← iwaniecPaperD2_eq_first_odd_failure]
      unfold iwaniecPaperD2
      exact add_comm _ _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedChildBands -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperD_child_sum_eq_band (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) :
    (∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
      iwaniecPaperD rank (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) =
    ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((rank + 3 : Nat) : Real)))
        (Real.exp (Real.log level / s)),
      iwaniecPaperD rank (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  classical
  unfold iwaniecStrictPrimeBand
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hband : Real.exp (Real.log level / ((rank + 3 : Nat) : Real)) ≤ (p : Real)
  · rw [if_pos hband]
  · rw [if_neg hband]
    have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
    have hchild := (iwaniecStoppedChild_domain hy hs hp).1
    have ht := iwaniecStoppedChild_parameter_below_root rank hy hprime (lt_of_not_ge hband)
    rw [iwaniecPaperD_zero_of_parameter rank hchild ht, zero_div]

theorem iwaniecPaperQ_child_sum_eq_band (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) :
    (∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
      iwaniecPaperQ rank (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) =
    ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((rank + 3 : Nat) : Real)))
        (Real.exp (Real.log level / s)),
      iwaniecPaperQ rank (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  classical
  unfold iwaniecStrictPrimeBand
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hband : Real.exp (Real.log level / ((rank + 3 : Nat) : Real)) ≤ (p : Real)
  · rw [if_pos hband]
  · rw [if_neg hband]
    have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
    have hchild := (iwaniecStoppedChild_domain hy hs hp).1
    have ht := iwaniecStoppedChild_parameter_below_root rank hy hprime (lt_of_not_ge hband)
    rw [iwaniecPaperQ_zero_of_parameter rank hchild ht, zero_div]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma15 -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Iwaniec 1971, Lemma 15, odd case with the displayed first-prime
lower root, strict upper endpoint, and exact logarithmic child parameter. -/
theorem iwaniecLemma15_odd (n : Nat) (hn : 1 ≤ n) {level s : Real}
    (hy : 1 < level) (hs : 3 ≤ s) :
    iwaniecPaperD (2 * n + 1) level s =
      ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((2 * n + 3 : Nat) : Real)))
          (Real.exp (Real.log level / s)),
        iwaniecPaperD (2 * n) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  rw [iwaniecPaperD_odd_recursion_unbanded n hy hs,
    iwaniecPaperD_child_sum_eq_band (2 * n) hy (show 1 ≤ s by linarith)]

/-- Lemma 15, even case. The hypothesis n>=1 keeps the d2 base separate. -/
theorem iwaniecLemma15_even (n : Nat) (hn : 1 ≤ n) {level s : Real}
    (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperD (2 * n + 2) level s =
      ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((2 * n + 4 : Nat) : Real)))
          (Real.exp (Real.log level / s)),
        iwaniecPaperD (2 * n + 1) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  rw [iwaniecPaperD_even_recursion_unbanded n hn hy hs,
    iwaniecPaperD_child_sum_eq_band (2 * n + 1) hy (show 1 ≤ s by linarith)]

/-- The odd Q corollary on printed page 22. -/
theorem iwaniecPaperQ_odd_recursion (n : Nat) (hn : 1 ≤ n) {level s : Real}
    (hy : 1 < level) (hs : 3 ≤ s) :
    iwaniecPaperQ (2 * n + 1) level s =
      ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((2 * n + 3 : Nat) : Real)))
          (Real.exp (Real.log level / s)),
        iwaniecPaperQ (2 * n) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real) := by
  rw [iwaniecPaperQ_odd_recursion_unbanded n hy hs,
    iwaniecPaperQ_child_sum_eq_band (2 * n) hy (show 1 ≤ s by linarith)]

/-- The even Q corollary, including the literal d2 correction term. -/
theorem iwaniecPaperQ_even_recursion (n : Nat) (hn : 1 ≤ n) {level s : Real}
    (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperQ (2 * n + 2) level s =
      (∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / ((2 * n + 4 : Nat) : Real)))
          (Real.exp (Real.log level / s)),
        iwaniecPaperQ (2 * n + 1) (level / p) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) +
      iwaniecPaperD2 level s := by
  rw [iwaniecPaperQ_even_recursion_unbanded n hy hs,
    iwaniecPaperQ_child_sum_eq_band (2 * n + 1) hy (show 1 ≤ s by linarith)]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedWord -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal stopped tuple: all selections before the last pass,
and the last selection fails the active cubic condition. -/
def iwaniecCubicStoppedWord : Nat → Real → List Nat → Prop
  | _, _, [] => False
  | offset, level, p :: tail =>
      if tail = [] then ¬(Even offset ∨ (p : Real) ^ 3 < level)
      else (Even offset ∨ (p : Real) ^ 3 < level) ∧
        iwaniecCubicStoppedWord (offset + 1) (level / p) tail

/-- Exact reciprocal tuple weight. R is evaluated at the failed last
prime; earlier successful selections contribute their reciprocal factors. -/
def iwaniecStoppedWordWeight : Nat → Real → List Nat → Real
  | _, _, [] => 0
  | offset, level, p :: tail =>
      if Even offset ∨ (p : Real) ^ 3 < level then
        (p : Real)⁻¹ * iwaniecStoppedWordWeight (offset + 1) (level / p) tail
      else if tail = [] then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0

@[simp] theorem iwaniecCubicStoppedWord_nil (offset : Nat) (level : Real) :
    ¬iwaniecCubicStoppedWord offset level [] := by simp [iwaniecCubicStoppedWord]

theorem iwaniecCubicStoppedWord_singleton (offset : Nat) (level : Real) (p : Nat) :
    iwaniecCubicStoppedWord offset level [p] ↔ ¬(Even offset ∨ (p : Real) ^ 3 < level) := by
  simp [iwaniecCubicStoppedWord]

theorem iwaniecCubicStoppedWord_cons_cons (offset : Nat) (level : Real) (p q : Nat) (tail : List Nat) :
    iwaniecCubicStoppedWord offset level (p :: q :: tail) ↔
      (Even offset ∨ (p : Real) ^ 3 < level) ∧ iwaniecCubicStoppedWord (offset + 1) (level / p) (q :: tail) := by
  simp only [iwaniecCubicStoppedWord, List.cons_ne_nil, if_false]

theorem iwaniecCubicStoppedWord_add_two (offset : Nat) (level : Real) (word : List Nat) :
    iwaniecCubicStoppedWord (offset + 2) level word ↔ iwaniecCubicStoppedWord offset level word := by
  induction word generalizing offset level with
  | nil => simp
  | cons p tail ih =>
      have he : Even (offset + 2) ↔ Even offset := by
        simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
        omega
      simp only [iwaniecCubicStoppedWord, he]
      rw [show offset + 2 + 1 = (offset + 1) + 2 by omega, ih]

@[simp] theorem iwaniecStoppedWordWeight_nil (offset : Nat) (level : Real) :
    iwaniecStoppedWordWeight offset level [] = 0 := rfl

theorem iwaniecStoppedWordWeight_nonneg (offset : Nat) (level : Real) (word : List Nat) :
    0 ≤ iwaniecStoppedWordWeight offset level word := by
  induction word generalizing offset level with
  | nil => simp
  | cons p tail ih =>
      rw [iwaniecStoppedWordWeight]
      split
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (ih (offset + 1) (level / p))
      · split
        · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (iwaniecPaperR_pos _).le
        · exact le_rfl

theorem iwaniecStoppedWordWeight_le_inv_prod (offset : Nat) (level : Real) (word : List Nat) :
    iwaniecStoppedWordWeight offset level word ≤ (word.prod : Real)⁻¹ := by
  induction word generalizing offset level with
  | nil => simp
  | cons p tail ih =>
      have hp0 : 0 ≤ (p : Real)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      rw [iwaniecStoppedWordWeight]
      by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
      · rw [if_pos hc]
        have hh := mul_le_mul_of_nonneg_left (ih (offset + 1) (level / p)) hp0
        simpa only [List.prod_cons, Nat.cast_mul, mul_inv_rev, mul_comm] using hh
      · rw [if_neg hc]
        by_cases ht : tail = []
        · subst tail
          simpa using mul_le_mul_of_nonneg_left (iwaniecPaperR_le_one (p : Real)) hp0
        · rw [if_neg ht]
          exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem iwaniecStoppedWordWeight_zero_of_not_stopped (offset : Nat) (level : Real) (word : List Nat)
    (hnot : ¬iwaniecCubicStoppedWord offset level word) : iwaniecStoppedWordWeight offset level word = 0 := by
  classical
  induction word generalizing offset level with
  | nil => simp
  | cons p tail ih =>
      rw [iwaniecStoppedWordWeight]
      by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
      · rw [if_pos hc]
        by_cases ht : tail = []
        · subst tail
          simp
        · have hchild : ¬iwaniecCubicStoppedWord (offset + 1) (level / p) tail := by
            intro hh
            exact hnot (by simpa only [iwaniecCubicStoppedWord, if_neg ht] using And.intro hc hh)
          rw [ih (offset + 1) (level / p) hchild, mul_zero]
      · rw [if_neg hc]
        by_cases ht : tail = []
        · subst tail
          exact (hnot (by simpa only [iwaniecCubicStoppedWord, if_true] using hc)).elim
        · rw [if_neg ht]

end

end Erdos1212Kernel
end
