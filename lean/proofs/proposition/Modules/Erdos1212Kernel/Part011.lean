import Erdos1212Kernel.Part005
import Erdos1212Kernel.Part006
import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part010
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Erdos1212Kernel.IwaniecBuchstabPrimal -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecWExtended (s : Real) : Real :=
  if s ≤ 2 then
    2 * s - iwaniecSieveNormalizationC
  else if s ≤ 3 then
    s - iwaniecSieveNormalizationC + iwaniecEvenSieveSeries s
  else
    iwaniecEvenSieveSeries s - iwaniecOddSieveSeries s

theorem iwaniecWExtended_of_le_two
    {s : Real} (hs : s ≤ 2) :
    iwaniecWExtended s = 2 * s - iwaniecSieveNormalizationC := by
  simp [iwaniecWExtended, hs]

theorem iwaniecWExtended_of_two_lt_of_le_three
    {s : Real} (hlower : 2 < s) (hupper : s ≤ 3) :
    iwaniecWExtended s =
      s - iwaniecSieveNormalizationC + iwaniecEvenSieveSeries s := by
  simp [iwaniecWExtended, not_le.mpr hlower, hupper]

theorem iwaniecWExtended_of_three_lt
    {s : Real} (hs : 3 < s) :
    iwaniecWExtended s =
      iwaniecEvenSieveSeries s - iwaniecOddSieveSeries s := by
  simp [iwaniecWExtended, not_le.mpr (by linarith : 2 < s), not_le.mpr hs]

theorem iwaniecWExtended_two :
    iwaniecWExtended 2 = 4 - iwaniecSieveNormalizationC := by
  rw [iwaniecWExtended_of_le_two (le_refl (2 : Real))]
  ring

theorem iwaniecWExtended_three :
    iwaniecWExtended 3 =
      iwaniecEvenSieveSeries 3 - iwaniecOddSieveSeries 3 := by
  unfold iwaniecWExtended iwaniecSieveNormalizationC
  norm_num
  ring

theorem iwaniecOddSieveSeries_hasDerivWithinAt_three_right :
    HasDerivWithinAt iwaniecOddSieveSeries
      (-iwaniecEvenSeriesKernel 3) (Set.Ici (3 : Real)) 3 := by
  let kernel := iwaniecEvenSeriesKernel
  have hcontOn : ContinuousOn kernel (Set.Ici (3 : Real)) :=
    iwaniecEvenSeriesKernel_continuousOn_Ici
  have hcont : ContinuousWithinAt kernel (Set.Ioi (3 : Real)) 3 :=
    (hcontOn 3 (by simp)).mono Set.Ioi_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter kernel
      (nhdsWithin (3 : Real) (Set.Ioi 3)) := by
    exact ⟨Set.Ioi 3, self_mem_nhdsWithin,
      (hcontOn.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
  have hprim : HasDerivWithinAt
      (fun u : Real => ∫ x in (3 : Real)..u, kernel x)
      (kernel 3) (Set.Ici (3 : Real)) 3 :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (by rw [intervalIntegrable_iff]; simp : IntervalIntegrable kernel volume 3 3)
      hmeas hcont
  let model := fun u : Real =>
    (∫ x in Set.Ioi (3 : Real), kernel x) - ∫ x in (3 : Real)..u, kernel x
  have hmodel : HasDerivWithinAt model (-kernel 3) (Set.Ici (3 : Real)) 3 := by
    dsimp [model]
    convert (hasDerivAt_const (3 : Real)
      (∫ x in Set.Ioi (3 : Real), kernel x)).hasDerivWithinAt.sub hprim using 1 <;>
      ring
  have heq : iwaniecOddSieveSeries =ᶠ[nhdsWithin (3 : Real) (Set.Ici 3)]
      model := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have huThree : 3 ≤ u := hu
    have hintThree : IntegrableOn kernel (Set.Ioi (3 : Real)) :=
      integrableOn_iwaniecEvenSeriesKernel_Ioi (le_refl 3)
    have hintU : IntegrableOn kernel (Set.Ioi u) :=
      integrableOn_iwaniecEvenSeriesKernel_Ioi huThree
    have hadd := integral_interval_add_Ioi hintThree hintU
    rw [iwaniecOddSieveSeries_eq_integral_Ioi huThree]
    change (∫ x in Set.Ioi u, kernel x) = model u
    dsimp [model]
    linarith
  apply hmodel.congr_of_eventuallyEq heq
  rw [iwaniecOddSieveSeries_eq_integral_Ioi (le_refl (3 : Real))]
  change (∫ x in Set.Ioi (3 : Real), kernel x) = model 3
  dsimp [model]
  simp

theorem iwaniecWExtended_hasDerivAt_of_two_lt_of_lt_three
    {s : Real} (hlower : 2 < s) (hupper : s < 3) :
    HasDerivAt iwaniecWExtended
      (iwaniecWExtended (s - 1) / (s - 1)) s := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_of_lt_four hlower
    (by linarith : s < 4)
  have hmodel := ((hasDerivAt_id s).sub_const iwaniecSieveNormalizationC).add hf
  have heq : iwaniecWExtended =ᶠ[nhds s]
      (fun x : Real => x - iwaniecSieveNormalizationC + iwaniecEvenSieveSeries x) := by
    filter_upwards [Ioo_mem_nhds hlower hupper] with x hx
    exact iwaniecWExtended_of_two_lt_of_le_three hx.1 hx.2.le
  have hraw := hmodel.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  rw [iwaniecWExtended_of_le_two (by linarith : s - 1 ≤ 2)]
  unfold iwaniecOddSeriesKernel iwaniecSieveNormalizationC
  rw [iwaniecOddSieveSeries_eq_three (by linarith : 1 ≤ s - 1)
    (by linarith : s - 1 ≤ 3)]
  field_simp [show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecWExtended_hasDerivAt_three :
    HasDerivAt iwaniecWExtended
      (iwaniecWExtended (3 - 1) / (3 - 1)) 3 := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_of_lt_four
    (by norm_num : (2 : Real) < 3) (by norm_num : (3 : Real) < 4)
  have hleftModel := ((hasDerivAt_id (3 : Real)).sub_const
    iwaniecSieveNormalizationC).add hf
  have hleft : HasDerivWithinAt iwaniecWExtended
      (iwaniecWExtended (3 - 1) / (3 - 1)) (Set.Iic (3 : Real)) 3 := by
    have heq : iwaniecWExtended =ᶠ[nhdsWithin (3 : Real) (Set.Iic 3)]
        (fun x : Real =>
          x - iwaniecSieveNormalizationC + iwaniecEvenSieveSeries x) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Ioi_mem_nhds (show (2 : Real) < 3 by norm_num)),
        self_mem_nhdsWithin] with x hxLower hxUpper
      exact iwaniecWExtended_of_two_lt_of_le_three hxLower hxUpper
    have htemp := hleftModel.hasDerivWithinAt.congr_of_eventuallyEq heq (by
      rw [iwaniecWExtended_three]
      unfold iwaniecSieveNormalizationC
      simp only [Pi.add_apply, id_eq]
      ring)
    refine htemp.congr_deriv ?_
    norm_num
    rw [iwaniecWExtended_two]
    unfold iwaniecOddSeriesKernel iwaniecSieveNormalizationC
    norm_num
    rw [iwaniecOddSieveSeries_eq_three (by norm_num : (1 : Real) ≤ 2)
      (by norm_num : (2 : Real) ≤ 3)]
    ring
  have hrightModel := hf.hasDerivWithinAt.sub
    iwaniecOddSieveSeries_hasDerivWithinAt_three_right
  have hright : HasDerivWithinAt iwaniecWExtended
      (iwaniecWExtended (3 - 1) / (3 - 1)) (Set.Ici (3 : Real)) 3 := by
    have htemp := hrightModel.congr_of_mem
      (f₁ := iwaniecWExtended) (by
        intro x hx
        change 3 ≤ x at hx
        rcases hx.eq_or_lt with heq | hlt
        · subst x
          exact iwaniecWExtended_three
        · exact iwaniecWExtended_of_three_lt hlt)
      (by simp)
    refine htemp.congr_deriv ?_
    norm_num
    rw [iwaniecWExtended_two]
    unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
    norm_num
    rw [iwaniecOddSieveSeries_eq_three (by norm_num : (1 : Real) ≤ 2)
      (by norm_num : (2 : Real) ≤ 3)]
    rw [iwaniecEvenSieveSeries_two]
    unfold iwaniecSieveNormalizationC
    ring
  simpa using hleft.union hright

theorem iwaniecWExtended_hasDerivAt_of_three_lt_of_lt_four
    {s : Real} (hlower : 3 < s) (hupper : s < 4) :
    HasDerivAt iwaniecWExtended
      (iwaniecWExtended (s - 1) / (s - 1)) s := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_of_lt_four
    (by linarith : 2 < s) hupper
  have hF := iwaniecOddSieveSeries_hasDerivAt hlower
  have hmodel := hf.sub hF
  have heq : iwaniecWExtended =ᶠ[nhds s]
      (fun x : Real => iwaniecEvenSieveSeries x - iwaniecOddSieveSeries x) := by
    filter_upwards [Ioi_mem_nhds hlower] with x hx
    exact iwaniecWExtended_of_three_lt hx
  have hraw := hmodel.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  rw [iwaniecWExtended_of_two_lt_of_le_three (by linarith : 2 < s - 1)
    (by linarith : s - 1 ≤ 3)]
  unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
  rw [iwaniecOddSieveSeries_eq_three (by linarith : 1 ≤ s - 1)
    (by linarith : s - 1 ≤ 3)]
  unfold iwaniecSieveNormalizationC
  field_simp [show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecWExtended_hasDerivAt_four :
    HasDerivAt iwaniecWExtended
      (iwaniecWExtended (4 - 1) / (4 - 1)) 4 := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_four
  have hF := iwaniecOddSieveSeries_hasDerivAt (by norm_num : (3 : Real) < 4)
  have hmodel := hf.sub hF
  have heq : iwaniecWExtended =ᶠ[nhds (4 : Real)]
      (fun x : Real => iwaniecEvenSieveSeries x - iwaniecOddSieveSeries x) := by
    filter_upwards [Ioi_mem_nhds (show (3 : Real) < 4 by norm_num)] with x hx
    exact iwaniecWExtended_of_three_lt hx
  have hraw := hmodel.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  norm_num
  rw [iwaniecWExtended_three]
  unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
  norm_num
  ring

theorem iwaniecWExtended_hasDerivAt_of_four_lt
    {s : Real} (hs : 4 < s) :
    HasDerivAt iwaniecWExtended
      (iwaniecWExtended (s - 1) / (s - 1)) s := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_of_four_lt hs
  have hF := iwaniecOddSieveSeries_hasDerivAt (by linarith : 3 < s)
  have hmodel := hf.sub hF
  have heq : iwaniecWExtended =ᶠ[nhds s]
      (fun x : Real => iwaniecEvenSieveSeries x - iwaniecOddSieveSeries x) := by
    filter_upwards [Ioi_mem_nhds (by linarith : 3 < s)] with x hx
    exact iwaniecWExtended_of_three_lt hx
  have hraw := hmodel.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  rw [iwaniecWExtended_of_three_lt (by linarith : 3 < s - 1)]
  unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
  field_simp [show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecWExtended_hasDerivAt
    {s : Real} (hs : 2 < s) :
    HasDerivAt iwaniecWExtended
      (iwaniecWExtended (s - 1) / (s - 1)) s := by
  rcases lt_trichotomy s 3 with hlt3 | heq3 | hgt3
  · exact iwaniecWExtended_hasDerivAt_of_two_lt_of_lt_three hs hlt3
  · subst s
    exact iwaniecWExtended_hasDerivAt_three
  · rcases lt_trichotomy s 4 with hlt4 | heq4 | hgt4
    · exact iwaniecWExtended_hasDerivAt_of_three_lt_of_lt_four hgt3 hlt4
    · subst s
      exact iwaniecWExtended_hasDerivAt_four
    · exact iwaniecWExtended_hasDerivAt_of_four_lt hgt4

theorem iwaniecWExtended_continuousOn :
    ContinuousOn iwaniecWExtended (Set.Ici (1 : Real)) := by
  let low := fun s : Real => 2 * s - iwaniecSieveNormalizationC
  let middle := fun s : Real =>
    s - iwaniecSieveNormalizationC + iwaniecEvenSieveSeries s
  let high := fun s : Real =>
    iwaniecEvenSieveSeries s - iwaniecOddSieveSeries s
  let right := fun s : Real => if s ≤ 3 then middle s else high s
  have hright : ContinuousOn right (Set.Ici (2 : Real)) := by
    apply ContinuousOn.if (p := fun s : Real => s ≤ 3)
    · intro s hs
      have hset : {t : Real | t ≤ 3} = Set.Iic 3 := by ext; simp
      have hsFront : s ∈ frontier (Set.Iic (3 : Real)) := by
        simpa [hset] using hs.2
      have hsEq : s = 3 := by simpa using frontier_Iic_subset (3 : Real) hsFront
      subst s
      dsimp [middle, high]
      unfold iwaniecSieveNormalizationC
      ring
    · have hmiddle : ContinuousOn middle (Set.Ici (2 : Real)) := by
        dsimp [middle]
        exact (continuousOn_id.sub continuousOn_const).add
          iwaniecEvenSieveSeries_continuousOn
      exact hmiddle.mono Set.inter_subset_left
    · have hhigh : ContinuousOn high (Set.Ici (3 : Real)) := by
        dsimp [high]
        exact (iwaniecEvenSieveSeries_continuousOn.mono
          (Set.Ici_subset_Ici.mpr (by norm_num))).sub
          (iwaniecOddSieveSeries_continuousOn.mono
            (Set.Ici_subset_Ici.mpr (by norm_num)))
      apply hhigh.mono
      intro s hs
      have hsClosure := hs.2
      have hset : {t : Real | ¬t ≤ 3} = Set.Ioi 3 := by ext; simp
      rw [hset, closure_Ioi] at hsClosure
      exact hsClosure
  have hall : ContinuousOn (fun s : Real => if s ≤ 2 then low s else right s)
      (Set.Ici (1 : Real)) := by
    apply ContinuousOn.if (p := fun s : Real => s ≤ 2)
    · intro s hs
      have hset : {t : Real | t ≤ 2} = Set.Iic 2 := by ext; simp
      have hsFront : s ∈ frontier (Set.Iic (2 : Real)) := by
        simpa [hset] using hs.2
      have hsEq : s = 2 := by simpa using frontier_Iic_subset (2 : Real) hsFront
      subst s
      dsimp [low, right, middle]
      rw [iwaniecEvenSieveSeries_two]
      norm_num
      ring
    · have hlow : ContinuousOn low (Set.Ici (1 : Real)) := by
        dsimp [low]
        exact (continuousOn_const.mul continuousOn_id).sub continuousOn_const
      exact hlow.mono Set.inter_subset_left
    · apply hright.mono
      intro s hs
      have hsClosure := hs.2
      have hset : {t : Real | ¬t ≤ 2} = Set.Ioi 2 := by ext; simp
      rw [hset, closure_Ioi] at hsClosure
      exact hsClosure
  apply hall.congr
  intro s _hs
  by_cases htwo : s ≤ 2
  · simp [iwaniecWExtended, htwo, low]
  · by_cases hthree : s ≤ 3
    · simp [iwaniecWExtended, htwo, hthree, right, middle]
    · simp [iwaniecWExtended, htwo, hthree, right, high]

def iwaniecBuchstabScaled (s : Real) : Real :=
  (2 * s - iwaniecWExtended s) / iwaniecSieveNormalizationC

def iwaniecBuchstabFunction (s : Real) : Real :=
  iwaniecBuchstabScaled s / s

theorem iwaniecBuchstabFunction_initial
    {s : Real} (hlower : 1 ≤ s) (hupper : s ≤ 2) :
    iwaniecBuchstabFunction s = 1 / s := by
  unfold iwaniecBuchstabFunction iwaniecBuchstabScaled
  rw [iwaniecWExtended_of_le_two hupper]
  field_simp [iwaniecSieveNormalizationC_pos.ne', (by linarith : s ≠ 0)]
  ring

theorem iwaniecBuchstabScaled_hasDerivAt
    {s : Real} (hs : 2 < s) :
    HasDerivAt iwaniecBuchstabScaled (iwaniecBuchstabFunction (s - 1)) s := by
  have hW := iwaniecWExtended_hasDerivAt hs
  have hnum := (hasDerivAt_id s).const_mul 2 |>.sub hW
  have hraw := hnum.div_const iwaniecSieveNormalizationC
  unfold iwaniecBuchstabFunction
  unfold iwaniecBuchstabScaled
  refine hraw.congr_deriv ?_
  field_simp [iwaniecSieveNormalizationC_pos.ne',
    show s - 1 ≠ 0 by linarith]

theorem iwaniecBuchstab_mul_hasDerivAt
    {s : Real} (hs : 2 < s) :
    HasDerivAt (fun u : Real => u * iwaniecBuchstabFunction u)
      (iwaniecBuchstabFunction (s - 1)) s := by
  have hscaled := iwaniecBuchstabScaled_hasDerivAt hs
  have heq : (fun u : Real => u * iwaniecBuchstabFunction u) =ᶠ[nhds s]
      iwaniecBuchstabScaled := by
    filter_upwards [Ioi_mem_nhds (by linarith : (0 : Real) < s)] with u hu
    unfold iwaniecBuchstabFunction
    have huPos : 0 < u := hu
    field_simp [huPos.ne']
  exact hscaled.congr_of_eventuallyEq heq

theorem iwaniecBuchstabFunction_continuousOn :
    ContinuousOn iwaniecBuchstabFunction (Set.Ioi (1 : Real)) := by
  have hW : ContinuousOn iwaniecWExtended (Set.Ioi (1 : Real)) :=
    iwaniecWExtended_continuousOn.mono Set.Ioi_subset_Ici_self
  have hscaled : ContinuousOn iwaniecBuchstabScaled (Set.Ioi (1 : Real)) := by
    unfold iwaniecBuchstabScaled
    exact ((continuousOn_const.mul continuousOn_id).sub hW).div_const
      iwaniecSieveNormalizationC
  unfold iwaniecBuchstabFunction
  apply hscaled.div continuousOn_id
  intro s hs
  have hs' : 1 < s := hs
  simpa using (ne_of_gt (zero_lt_one.trans hs'))

theorem iwaniecBuchstabFunction_continuousOn_Ici :
    ContinuousOn iwaniecBuchstabFunction (Set.Ici (1 : Real)) := by
  have hscaled : ContinuousOn iwaniecBuchstabScaled (Set.Ici (1 : Real)) := by
    unfold iwaniecBuchstabScaled
    exact ((continuousOn_const.mul continuousOn_id).sub
      iwaniecWExtended_continuousOn).div_const iwaniecSieveNormalizationC
  unfold iwaniecBuchstabFunction
  apply hscaled.div continuousOn_id
  intro s hs
  have hs' : 1 ≤ s := hs
  exact ne_of_gt (zero_lt_one.trans_le hs')

theorem tendsto_iwaniecWExtended_atTop_zero :
    Tendsto iwaniecWExtended atTop (nhds 0) := by
  have hdiff := tendsto_iwaniecEvenSieveSeries_atTop_zero.sub
    tendsto_iwaniecOddSieveSeries_atTop_zero
  have heq : (fun s : Real =>
      iwaniecEvenSieveSeries s - iwaniecOddSieveSeries s) =ᶠ[atTop]
      iwaniecWExtended := by
    filter_upwards [eventually_gt_atTop (3 : Real)] with s hs
    exact (iwaniecWExtended_of_three_lt hs).symm
  simpa only [sub_self] using hdiff.congr' heq

theorem tendsto_iwaniecBuchstabFunction_atTop :
    Tendsto iwaniecBuchstabFunction atTop
      (nhds (2 / iwaniecSieveNormalizationC)) := by
  have hinv : Tendsto (fun s : Real => s⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have herror : Tendsto
      (fun s : Real =>
        iwaniecWExtended s * s⁻¹ * iwaniecSieveNormalizationC⁻¹)
      atTop (nhds 0) := by
    simpa using (tendsto_iwaniecWExtended_atTop_zero.mul hinv).mul
      (tendsto_const_nhds : Tendsto
        (fun _s : Real => iwaniecSieveNormalizationC⁻¹) atTop
        (nhds iwaniecSieveNormalizationC⁻¹))
  have hraw := (tendsto_const_nhds : Tendsto
      (fun _s : Real => 2 / iwaniecSieveNormalizationC) atTop
      (nhds (2 / iwaniecSieveNormalizationC))).sub herror
  have heq : (fun s : Real =>
      2 / iwaniecSieveNormalizationC -
        iwaniecWExtended s * s⁻¹ * iwaniecSieveNormalizationC⁻¹) =ᶠ[atTop]
      iwaniecBuchstabFunction := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
    unfold iwaniecBuchstabFunction
    unfold iwaniecBuchstabScaled
    field_simp [hs.ne', iwaniecSieveNormalizationC_pos.ne']
  simpa only [sub_zero] using hraw.congr' heq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecBuchstabAdjointAsymptotics -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnAdjointKernel (x : Real) : Real :=
  Real.exp (-x + deBruijnPhi x)

theorem tendsto_exp_neg_sub_one_mul_log_nhdsGT_zero :
    Tendsto (fun x : Real => (Real.exp (-x) - 1) * Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp : HasDerivAt (fun x : Real => Real.exp (-x)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : Real)).neg.exp
  have hratio : Tendsto
      (fun x : Real => (Real.exp (-x) - 1) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hslope := hexp.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hslope
  have hxlog : Tendsto (fun x : Real => x * Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_comm, pow_one] using
      (tendsto_log_mul_rpow_nhdsGT_zero (show (0 : Real) < 1 by norm_num))
  have hproduct := hratio.mul hxlog
  have heq : (fun x : Real =>
      (Real.exp (-x) - 1) / x * (x * Real.log x)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      (fun x : Real => (Real.exp (-x) - 1) * Real.log x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxNe : x ≠ 0 := hx.ne'
    field_simp [hxNe]
  simpa only [mul_zero, neg_zero] using hproduct.congr' heq

theorem tendsto_deBruijnPhi_nhdsGT_zero :
    Tendsto deBruijnPhi (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsum := tendsto_exp_neg_sub_one_mul_log_nhdsGT_zero.add
    tendsto_deBruijnLogDensity_intervalIntegral_nhdsGT_zero
  have heq : (fun x : Real =>
      (Real.exp (-x) - 1) * Real.log x +
        ∫ t in (0 : Real)..x, deBruijnLogDensity t) =ᶠ[
          nhdsWithin 0 (Set.Ioi 0)] deBruijnPhi := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold deBruijnPhi
    ring
  simpa only [zero_add] using hsum.congr' heq

theorem deBruijnPhi_continuousWithinAt_zero :
    ContinuousWithinAt deBruijnPhi (Set.Ici (0 : Real)) 0 := by
  have hright : ContinuousWithinAt deBruijnPhi (Set.Ioi (0 : Real)) 0 := by
    unfold ContinuousWithinAt
    simpa [deBruijnPhi, deBruijnLogDensity] using tendsto_deBruijnPhi_nhdsGT_zero
  have hset : Set.Ici (0 : Real) = Set.insert 0 (Set.Ioi 0) := by
    ext x
    change 0 ≤ x ↔ x = 0 ∨ 0 < x
    constructor
    · intro hx
      rcases hx.eq_or_lt with heq | hlt
      · exact Or.inl heq.symm
      · exact Or.inr hlt
    · rintro (rfl | hx)
      · exact le_rfl
      · exact hx.le
  rw [hset]
  exact continuousWithinAt_insert_self.mpr hright

theorem deBruijnPhi_antitoneOn :
    AntitoneOn deBruijnPhi (Set.Ici (0 : Real)) := by
  have hcontinuous : ContinuousOn deBruijnPhi (Set.Ici (0 : Real)) := by
    intro x hx
    change 0 ≤ x at hx
    rcases hx.eq_or_lt with heq | hpos
    · subst x
      exact deBruijnPhi_continuousWithinAt_zero
    · exact (deBruijnPhi_hasDerivAt hpos).continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : Real)) hcontinuous
  · intro x hx
    have hpos : 0 < x := by simpa using hx
    exact (deBruijnPhi_hasDerivAt hpos).differentiableAt.differentiableWithinAt
  · intro x hx
    have hpos : 0 < x := by simpa using hx
    rw [(deBruijnPhi_hasDerivAt hpos).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))) hpos.le

theorem deBruijnPhi_nonpos
    {x : Real} (hx : 0 ≤ x) :
    deBruijnPhi x ≤ 0 := by
  have hmono := deBruijnPhi_antitoneOn (show (0 : Real) ∈ Set.Ici 0 by simp) hx hx
  simpa [deBruijnPhi, deBruijnLogDensity] using hmono

theorem tendsto_deBruijnAdjointKernel_nhdsGT_zero :
    Tendsto deBruijnAdjointKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hinner : Tendsto (fun x : Real => -x + deBruijnPhi x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Tendsto (fun x : Real => x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left inf_le_left
    simpa using hid.neg.add tendsto_deBruijnPhi_nhdsGT_zero
  simpa [deBruijnAdjointKernel] using!
    Real.continuous_exp.continuousAt.tendsto.comp hinner

theorem deBruijnAdjointKernel_continuousOn :
    ContinuousOn deBruijnAdjointKernel (Set.Ioi (0 : Real)) := by
  intro x hx
  unfold deBruijnAdjointKernel
  exact (Real.continuous_exp.continuousAt.comp
    (continuousAt_id.neg.add
      (deBruijnPhi_hasDerivAt hx).continuousAt)).continuousWithinAt

theorem deBruijnAdjointKernel_nonneg
    (x : Real) : 0 ≤ deBruijnAdjointKernel x := by
  unfold deBruijnAdjointKernel
  positivity

theorem deBruijnAdjointKernel_le_one
    {x : Real} (hx : 0 ≤ x) :
    deBruijnAdjointKernel x ≤ 1 := by
  unfold deBruijnAdjointKernel
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith [deBruijnPhi_nonpos hx])

theorem integrableOn_deBruijnAdjointKernel' :
    IntegrableOn deBruijnAdjointKernel (Set.Ioi (0 : Real)) := by
  simpa [deBruijnAdjointKernel] using! integrableOn_deBruijnAdjointKernel

private def unscaledKernelF : ℝ → ℝ → ℝ := fun u x : Real => Real.exp (-u * x) * deBruijnAdjointKernel x

private lemma unscaledKernel_hmeas : ∀ᶠ u : Real in atTop,
      AEStronglyMeasurable (unscaledKernelF u) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with u
    have hcont : ContinuousOn (unscaledKernelF u) (Set.Ioi (0 : Real)) := by

      exact (by fun_prop : Continuous (fun x : Real => Real.exp (-u * x))).continuousOn.mul
        deBruijnAdjointKernel_continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma unscaledKernel_hbound : ∀ᶠ u : Real in atTop,
      ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
        ‖unscaledKernelF u x‖ ≤ deBruijnAdjointKernel x := by
    filter_upwards [eventually_ge_atTop (0 : Real)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hux : 0 ≤ u * x := mul_nonneg hu hx.le
    have hexpLe : Real.exp (-u * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    unfold unscaledKernelF
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (deBruijnAdjointKernel_nonneg x))]
    exact mul_le_of_le_one_left (deBruijnAdjointKernel_nonneg x) hexpLe

private lemma unscaledKernel_hlim : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun u : Real => unscaledKernelF u x) atTop (nhds 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hscale : Tendsto (fun u : Real => u * x) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hx).2 tendsto_id
    have hexp : Tendsto (fun u : Real => Real.exp (-(u * x))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    simpa [unscaledKernelF] using hexp.mul_const (deBruijnAdjointKernel x)

theorem tendsto_deBruijnAdjointFunction_atTop_zero :
    Tendsto deBruijnAdjointFunction atTop (nhds 0) := by
  have hresult := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi 0)) deBruijnAdjointKernel
    unscaledKernel_hmeas unscaledKernel_hbound integrableOn_deBruijnAdjointKernel' unscaledKernel_hlim
  have hresult0 : Tendsto (fun u : Real =>
      ∫ x in Set.Ioi (0 : Real), unscaledKernelF u x) atTop (nhds 0) := by
    simpa using hresult
  apply hresult0.congr'
  filter_upwards with u
  unfold deBruijnAdjointFunction
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp [unscaledKernelF, deBruijnAdjointKernel]

theorem deBruijnAdjointFunction_continuousWithinAt_zero :
    ContinuousWithinAt deBruijnAdjointFunction (Set.Ici (0 : Real)) 0 := by
  let F := fun u x : Real => Real.exp (-u * x) * deBruijnAdjointKernel x
  have hmeas : ∀ᶠ u : Real in nhdsWithin 0 (Set.Ici 0),
      AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with u
    have hcont : ContinuousOn (F u) (Set.Ioi (0 : Real)) := by
      dsimp [F]
      exact (by fun_prop : Continuous (fun x : Real => Real.exp (-u * x))).continuousOn.mul
        deBruijnAdjointKernel_continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ u : Real in nhdsWithin 0 (Set.Ici 0),
      ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
        ‖F u x‖ ≤ deBruijnAdjointKernel x := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hux : 0 ≤ u * x := mul_nonneg hu hx.le
    have hexpLe : Real.exp (-u * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (deBruijnAdjointKernel_nonneg x))]
    exact mul_le_of_le_one_left (deBruijnAdjointKernel_nonneg x) hexpLe
  have hlim : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun u : Real => F u x) (nhdsWithin 0 (Set.Ici 0))
        (nhds (deBruijnAdjointKernel x)) := by
    filter_upwards with x
    have hu : Tendsto (fun u : Real => u)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := tendsto_id.mono_left inf_le_left
    have hinner : Tendsto (fun u : Real => -u * x)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      simpa using hu.neg.mul_const x
    have hexp : Tendsto (fun u : Real => Real.exp (-u * x))
        (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
      simpa using! Real.continuous_exp.continuousAt.tendsto.comp hinner
    simpa [F] using hexp.mul_const (deBruijnAdjointKernel x)
  have hresult := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi 0)) deBruijnAdjointKernel
    hmeas hbound integrableOn_deBruijnAdjointKernel' hlim
  unfold ContinuousWithinAt
  have hresult' : Tendsto deBruijnAdjointFunction
      (nhdsWithin 0 (Set.Ici 0))
      (nhds (∫ x in Set.Ioi (0 : Real), deBruijnAdjointKernel x)) := by
    apply hresult.congr'
    filter_upwards with u
    unfold deBruijnAdjointFunction
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [F, deBruijnAdjointKernel]
  simpa [deBruijnAdjointFunction, deBruijnAdjointKernel] using hresult'

theorem mul_deBruijnAdjointFunction_eq_rescaled_integral
    {u : Real} (hu : 0 < u) :
    u * deBruijnAdjointFunction u =
      ∫ y in Set.Ioi (0 : Real),
        Real.exp (-y) * deBruijnAdjointKernel (y / u) := by
  let g := fun y : Real => Real.exp (-y) * deBruijnAdjointKernel (y / u)
  have hchange := integral_comp_mul_left_Ioi g (0 : Real) hu
  have hleft :
      (∫ x in Set.Ioi (0 : Real), g (u * x)) = deBruijnAdjointFunction u := by
    unfold deBruijnAdjointFunction
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [g, deBruijnAdjointKernel]
    rw [mul_div_cancel_left₀ x hu.ne']
    ring
  rw [hleft] at hchange
  dsimp [g] at hchange ⊢
  norm_num at hchange
  rw [hchange]
  field_simp [hu.ne']

private def scaledKernelF : ℝ → ℝ → ℝ := fun u y : Real =>
    Real.exp (-y) * deBruijnAdjointKernel (y / u)
private def scaledBound : ℝ → ℝ := fun y : Real => Real.exp (-y)

private lemma scaledKernel_hmeas : ∀ᶠ u : Real in atTop,
      AEStronglyMeasurable (scaledKernelF u) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
    have hcont : ContinuousOn (scaledKernelF u) (Set.Ioi (0 : Real)) := by

      have hdiv : ContinuousOn (fun y : Real => y / u) (Set.Ioi (0 : Real)) := by
        fun_prop
      have hkernel : ContinuousOn
          (fun y : Real => deBruijnAdjointKernel (y / u)) (Set.Ioi (0 : Real)) := by
        apply deBruijnAdjointKernel_continuousOn.comp hdiv
        intro y hy
        exact div_pos hy hu
      exact (by fun_prop : Continuous (fun y : Real => Real.exp (-y))).continuousOn.mul hkernel
    exact hcont.aestronglyMeasurable measurableSet_Ioi

private lemma scaledKernel_hbound : ∀ᶠ u : Real in atTop,
      ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)), ‖scaledKernelF u y‖ ≤ scaledBound y := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hK := deBruijnAdjointKernel_le_one (div_nonneg hy.le hu.le)
    unfold scaledKernelF
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (deBruijnAdjointKernel_nonneg (y / u)))]
    dsimp [scaledBound]
    calc
      Real.exp (-y) * deBruijnAdjointKernel (y / u) ≤
          Real.exp (-y) * 1 :=
        mul_le_mul_of_nonneg_left hK (Real.exp_nonneg _)
      _ = Real.exp (-y) := mul_one _

private lemma scaledKernel_hlim : ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun u : Real => scaledKernelF u y) atTop (nhds (scaledBound y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hinv : Tendsto (fun u : Real => u⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hzero : Tendsto (fun u : Real => y / u) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    have hpos : ∀ᶠ u : Real in atTop, y / u ∈ Set.Ioi (0 : Real) := by
      filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
      exact div_pos hy hu
    have hwithin : Tendsto (fun u : Real => y / u) atTop
        (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
    have hkernel := tendsto_deBruijnAdjointKernel_nhdsGT_zero.comp hwithin
    dsimp [scaledKernelF, scaledBound]
    simpa using tendsto_const_nhds.mul hkernel

theorem tendsto_mul_deBruijnAdjointFunction_atTop_one :
    Tendsto (fun u : Real => u * deBruijnAdjointFunction u)
      atTop (nhds 1) := by
  have hboundInt : Integrable scaledBound (volume.restrict (Set.Ioi 0)) := by
    simpa [scaledBound] using! exp_neg_integrableOn_Ioi (0 : Real) (show (0 : Real) < 1 by norm_num)
  have hresult := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi 0)) scaledBound scaledKernel_hmeas scaledKernel_hbound hboundInt scaledKernel_hlim
  have hintegral : (∫ y in Set.Ioi (0 : Real), scaledBound y) = 1 := by
    simpa [scaledBound] using integral_exp_neg_Ioi_zero
  rw [hintegral] at hresult
  apply hresult.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
  exact (mul_deBruijnAdjointFunction_eq_rescaled_integral hu).symm

theorem tendsto_succ_mul_deBruijnAdjointFunction_atTop_one :
    Tendsto (fun u : Real => (u + 1) * deBruijnAdjointFunction u)
      atTop (nhds 1) := by
  have hone : Tendsto deBruijnAdjointFunction atTop (nhds 0) :=
    tendsto_deBruijnAdjointFunction_atTop_zero
  have hsum := tendsto_mul_deBruijnAdjointFunction_atTop_one.add hone
  convert hsum using 1
  · ext u
    ring
  · norm_num

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecBuchstabInvariant -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecAdjointPairIntegrand (u : Real) : Real :=
  deBruijnAdjointFunction u * iwaniecBuchstabFunction u

def iwaniecAdjointPairPrimitive (s : Real) : Real :=
  ∫ u in (1 : Real)..s, iwaniecAdjointPairIntegrand u

def iwaniecBuchstabInvariant (t : Real) : Real :=
  deBruijnAdjointFunction t * iwaniecBuchstabScaled (t + 1) +
    (iwaniecAdjointPairPrimitive (t + 1) - iwaniecAdjointPairPrimitive t)

theorem deBruijnAdjointFunction_continuousOn_Ici :
    ContinuousOn deBruijnAdjointFunction (Set.Ici (0 : Real)) := by
  intro u hu
  change 0 ≤ u at hu
  rcases hu.eq_or_lt with heq | hpos
  · subst u
    exact deBruijnAdjointFunction_continuousWithinAt_zero
  · exact (deBruijnAdjointFunction_hasDerivAt hpos).continuousAt.continuousWithinAt

theorem iwaniecAdjointPairIntegrand_continuousOn :
    ContinuousOn iwaniecAdjointPairIntegrand (Set.Ici (1 : Real)) := by
  unfold iwaniecAdjointPairIntegrand
  exact (deBruijnAdjointFunction_continuousOn_Ici.mono
    (Set.Ici_subset_Ici.mpr (by norm_num))).mul
    iwaniecBuchstabFunction_continuousOn_Ici

theorem iwaniecAdjointPairIntegrand_intervalIntegrable
    {a b : Real} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable iwaniecAdjointPairIntegrand volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply iwaniecAdjointPairIntegrand_continuousOn.mono
  intro x hx
  exact (le_min ha hb).trans hx.1

theorem iwaniecAdjointPairPrimitive_hasDerivAt
    {s : Real} (hs : 1 < s) :
    HasDerivAt iwaniecAdjointPairPrimitive (iwaniecAdjointPairIntegrand s) s := by
  have hcontIoi : ContinuousOn iwaniecAdjointPairIntegrand (Set.Ioi (1 : Real)) :=
    iwaniecAdjointPairIntegrand_continuousOn.mono Set.Ioi_subset_Ici_self
  unfold iwaniecAdjointPairPrimitive
  exact intervalIntegral.integral_hasDerivAt_right
    (iwaniecAdjointPairIntegrand_intervalIntegrable (le_refl 1) hs.le)
    (hcontIoi.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hcontIoi.continuousAt (Ioi_mem_nhds hs))

theorem iwaniecAdjointPairPrimitive_sub_eq_window
    {t : Real} (ht : 1 ≤ t) :
    iwaniecAdjointPairPrimitive (t + 1) - iwaniecAdjointPairPrimitive t =
      ∫ u in t..(t + 1), iwaniecAdjointPairIntegrand u := by
  unfold iwaniecAdjointPairPrimitive
  exact intervalIntegral.integral_interval_sub_left
    (iwaniecAdjointPairIntegrand_intervalIntegrable (le_refl 1) (by linarith))
    (iwaniecAdjointPairIntegrand_intervalIntegrable (le_refl 1) ht)

theorem iwaniecBuchstabScaled_eq_mul
    {s : Real} (hs : s ≠ 0) :
    iwaniecBuchstabScaled s = s * iwaniecBuchstabFunction s := by
  unfold iwaniecBuchstabFunction
  field_simp [hs]

theorem iwaniecBuchstabInvariant_hasDerivAt
    {t : Real} (ht : 1 < t) :
    HasDerivAt iwaniecBuchstabInvariant 0 t := by
  have hh := deBruijnAdjointFunction_hasDerivAt (by linarith : 0 < t)
  have hshift : HasDerivAt (fun x : Real => x + 1) 1 t :=
    (hasDerivAt_id t).add_const 1
  have hscaled := (iwaniecBuchstabScaled_hasDerivAt
    (by linarith : 2 < t + 1)).comp t hshift
  have hproduct := hh.mul hscaled
  have hprimRight := (iwaniecAdjointPairPrimitive_hasDerivAt
    (by linarith : 1 < t + 1)).comp t hshift
  have hprimLeft := iwaniecAdjointPairPrimitive_hasDerivAt ht
  have hraw := hproduct.add (hprimRight.sub hprimLeft)
  unfold iwaniecBuchstabInvariant
  refine hraw.congr_deriv ?_
  simp only [Function.comp_apply, mul_one, add_sub_cancel_right]
  have hadjoint : (t + 1) * deriv deBruijnAdjointFunction t +
      deBruijnAdjointFunction (t + 1) = 0 := by
    convert deBruijnAdjoint_equation
      (u := t + 1) (by linarith : 1 < t + 1) using 1 <;> ring
  rw [hh.deriv] at hadjoint
  have hscaledEq := iwaniecBuchstabScaled_eq_mul
    (s := t + 1) (by linarith : t + 1 ≠ 0)
  rw [hscaledEq]
  unfold iwaniecAdjointPairIntegrand
  calc
    -(∫ x in Set.Ioi 0, deBruijnAdjointMoment (t + 1) x) *
          ((t + 1) * iwaniecBuchstabFunction (t + 1)) +
        deBruijnAdjointFunction t * iwaniecBuchstabFunction t +
        (deBruijnAdjointFunction (t + 1) * iwaniecBuchstabFunction (t + 1) -
          deBruijnAdjointFunction t * iwaniecBuchstabFunction t) =
        iwaniecBuchstabFunction (t + 1) *
          ((t + 1) * (-(∫ x in Set.Ioi 0,
            deBruijnAdjointMoment (t + 1) x)) +
            deBruijnAdjointFunction (t + 1)) := by ring
    _ = 0 := by rw [hadjoint, mul_zero]

theorem iwaniecBuchstabInvariant_eq_of_one_lt
    {s t : Real} (hs : 1 < s) (ht : 1 < t) :
    iwaniecBuchstabInvariant s = iwaniecBuchstabInvariant t := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
  · intro x hx
    exact (iwaniecBuchstabInvariant_hasDerivAt hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (iwaniecBuchstabInvariant_hasDerivAt hx).deriv
  · exact hs
  · exact ht

theorem tendsto_iwaniecAdjointPairIntegrand_atTop_zero :
    Tendsto iwaniecAdjointPairIntegrand atTop (nhds 0) := by
  unfold iwaniecAdjointPairIntegrand
  simpa using tendsto_deBruijnAdjointFunction_atTop_zero.mul
    tendsto_iwaniecBuchstabFunction_atTop

theorem tendsto_iwaniecAdjointPairWindow_atTop_zero :
    Tendsto (fun t : Real =>
      ∫ u in t..(t + 1), iwaniecAdjointPairIntegrand u) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp tendsto_iwaniecAdjointPairIntegrand_atTop_zero
      (ε / 2) (half_pos hε) with ⟨A, hA⟩
  refine ⟨max A 1, ?_⟩
  intro t ht
  have htA : A ≤ t := (le_max_left _ _).trans ht
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t) (b := t + 1) (C := ε / 2)
    (f := iwaniecAdjointPairIntegrand) (by
      intro u hu
      have htu : t ≤ u := by
        rw [Set.uIoc_of_le (by linarith : t ≤ t + 1)] at hu
        exact hu.1.le
      have hdist := hA u (htA.trans htu)
      simpa [dist_eq_norm] using hdist.le)
  calc
    dist (∫ u in t..(t + 1), iwaniecAdjointPairIntegrand u) 0 =
        ‖∫ u in t..(t + 1), iwaniecAdjointPairIntegrand u‖ := by
      simpa using (dist_zero_right
        (∫ u in t..(t + 1), iwaniecAdjointPairIntegrand u))
    _ ≤ (ε / 2) * |(t + 1) - t| := hbound
    _ = ε / 2 := by rw [show (t + 1) - t = 1 by ring]; simp
    _ < ε := half_lt_self hε

theorem tendsto_iwaniecBuchstabInvariant_atTop :
    Tendsto iwaniecBuchstabInvariant atTop
      (nhds (2 / iwaniecSieveNormalizationC)) := by
  have hshiftTop : Tendsto (fun t : Real => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hwShift := tendsto_iwaniecBuchstabFunction_atTop.comp hshiftTop
  have hfirst := tendsto_succ_mul_deBruijnAdjointFunction_atTop_one.mul hwShift
  have hraw := hfirst.add tendsto_iwaniecAdjointPairWindow_atTop_zero
  have heq : (fun t : Real =>
      ((t + 1) * deBruijnAdjointFunction t) *
          iwaniecBuchstabFunction (t + 1) +
        ∫ u in t..(t + 1), iwaniecAdjointPairIntegrand u) =ᶠ[atTop]
      iwaniecBuchstabInvariant := by
    filter_upwards [eventually_ge_atTop (1 : Real)] with t ht
    unfold iwaniecBuchstabInvariant
    rw [iwaniecAdjointPairPrimitive_sub_eq_window ht]
    rw [iwaniecBuchstabScaled_eq_mul (by linarith : t + 1 ≠ 0)]
    ring
  simpa only [one_mul, add_zero] using hraw.congr' heq

theorem iwaniecBuchstabInvariant_eq_limit_of_one_lt
    {t : Real} (ht : 1 < t) :
    iwaniecBuchstabInvariant t = 2 / iwaniecSieveNormalizationC := by
  have heq : (fun _s : Real => iwaniecBuchstabInvariant t) =ᶠ[atTop]
      iwaniecBuchstabInvariant := by
    filter_upwards [eventually_gt_atTop (1 : Real)] with s hs
    exact iwaniecBuchstabInvariant_eq_of_one_lt ht hs
  have hsame : Tendsto iwaniecBuchstabInvariant atTop
      (nhds (iwaniecBuchstabInvariant t)) :=
    (tendsto_const_nhds : Tendsto (fun _s : Real => iwaniecBuchstabInvariant t)
      atTop (nhds (iwaniecBuchstabInvariant t))).congr' heq
  exact tendsto_nhds_unique hsame tendsto_iwaniecBuchstabInvariant_atTop

theorem iwaniecAdjointPairPrimitive_continuousWithinAt_one :
    ContinuousWithinAt iwaniecAdjointPairPrimitive (Set.Ici (1 : Real)) 1 := by
  have hlocal : ContinuousOn iwaniecAdjointPairPrimitive (Set.Icc (1 : Real) 2) := by
    simpa [iwaniecAdjointPairPrimitive,
      Set.uIcc_of_le (by norm_num : (1 : Real) ≤ 2)] using!
      intervalIntegral.continuousOn_primitive_interval'
        (iwaniecAdjointPairIntegrand_intervalIntegrable
          (le_refl 1) (by norm_num : (1 : Real) ≤ 2))
        (show (1 : Real) ∈ Set.uIcc 1 2 by simp)
  have hsets : Set.Icc (1 : Real) 2 =ᶠ[nhds (1 : Real)] Set.Ici 1 := by
    filter_upwards [Iic_mem_nhds (show (1 : Real) < 2 by norm_num)] with x hx
    apply propext
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, hx⟩
  exact (hlocal 1 (show (1 : Real) ∈ Set.Icc 1 2 by constructor <;> norm_num)).congr_set hsets

theorem iwaniecBuchstabInvariant_continuousWithinAt_one :
    ContinuousWithinAt iwaniecBuchstabInvariant (Set.Ioi (1 : Real)) 1 := by
  have hh : ContinuousAt deBruijnAdjointFunction 1 :=
    (deBruijnAdjointFunction_hasDerivAt (by norm_num)).continuousAt
  have hscaled : ContinuousAt iwaniecBuchstabScaled 2 := by
    have hcont : ContinuousOn iwaniecBuchstabScaled (Set.Ici (1 : Real)) := by
      unfold iwaniecBuchstabScaled
      exact ((continuousOn_const.mul continuousOn_id).sub
        iwaniecWExtended_continuousOn).div_const iwaniecSieveNormalizationC
    exact hcont.continuousAt (Ici_mem_nhds (by norm_num : (1 : Real) < 2))
  have hshift : ContinuousAt (fun t : Real => t + 1) 1 := by fun_prop
  have hscaledShift : ContinuousAt
      (fun t : Real => iwaniecBuchstabScaled (t + 1)) 1 := by
    simpa [Function.comp_def] using hscaled.comp_of_eq hshift (by norm_num)
  have hprimRight : ContinuousAt iwaniecAdjointPairPrimitive 2 :=
    (iwaniecAdjointPairPrimitive_hasDerivAt (by norm_num)).continuousAt
  have hprimShift : ContinuousAt
      (fun t : Real => iwaniecAdjointPairPrimitive (t + 1)) 1 := by
    simpa [Function.comp_def] using hprimRight.comp_of_eq hshift (by norm_num)
  unfold iwaniecBuchstabInvariant
  exact (hh.mul hscaledShift).continuousWithinAt.add
    (hprimShift.continuousWithinAt.sub
      (iwaniecAdjointPairPrimitive_continuousWithinAt_one.mono
        Set.Ioi_subset_Ici_self))

theorem iwaniecBuchstabInvariant_one_eq_limit :
    iwaniecBuchstabInvariant 1 = 2 / iwaniecSieveNormalizationC := by
  have heq : iwaniecBuchstabInvariant =ᶠ[nhdsWithin (1 : Real) (Set.Ioi 1)]
      (fun _t : Real => 2 / iwaniecSieveNormalizationC) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact iwaniecBuchstabInvariant_eq_limit_of_one_lt ht
  have hlimit : Tendsto iwaniecBuchstabInvariant
      (nhdsWithin (1 : Real) (Set.Ioi 1))
      (nhds (2 / iwaniecSieveNormalizationC)) :=
    (tendsto_const_nhds : Tendsto
      (fun _t : Real => 2 / iwaniecSieveNormalizationC)
      (nhdsWithin (1 : Real) (Set.Ioi 1))
      (nhds (2 / iwaniecSieveNormalizationC))).congr' heq.symm
  exact tendsto_nhds_unique iwaniecBuchstabInvariant_continuousWithinAt_one.tendsto hlimit

def deBruijnAdjointInitialDerivative (t : Real) : Real :=
  -deBruijnAdjointFunction (t + 1) / (t + 1)

theorem deBruijnAdjointFunction_hasDerivAt_initial
    {t : Real} (ht : 0 < t) :
    HasDerivAt deBruijnAdjointFunction (deBruijnAdjointInitialDerivative t) t := by
  have hh := deBruijnAdjointFunction_hasDerivAt ht
  refine hh.congr_deriv ?_
  have hadjoint : (t + 1) * deriv deBruijnAdjointFunction t +
      deBruijnAdjointFunction (t + 1) = 0 := by
    convert deBruijnAdjoint_equation
      (u := t + 1) (by linarith : 1 < t + 1) using 1 <;> ring
  rw [hh.deriv] at hadjoint
  unfold deBruijnAdjointInitialDerivative
  field_simp [show t + 1 ≠ 0 by linarith]
  linarith

theorem deBruijnAdjoint_initial_identity :
    deBruijnAdjointFunction 1 +
      (∫ u in (1 : Real)..2, deBruijnAdjointFunction u / u) =
        deBruijnAdjointFunction 0 := by
  have hcont : ContinuousOn deBruijnAdjointFunction (Set.Icc (0 : Real) 1) :=
    deBruijnAdjointFunction_continuousOn_Ici.mono (by
      intro t ht
      exact ht.1)
  have hdCont : ContinuousOn deBruijnAdjointInitialDerivative
      (Set.Icc (0 : Real) 1) := by
    intro t ht
    unfold deBruijnAdjointInitialDerivative
    have hshift : ContinuousAt (fun x : Real => x + 1) t := by fun_prop
    have hh : ContinuousAt deBruijnAdjointFunction (t + 1) :=
      (deBruijnAdjointFunction_hasDerivAt (by linarith [ht.1])).continuousAt
    have hcompH : ContinuousAt
        (fun x : Real => deBruijnAdjointFunction (x + 1)) t :=
      ContinuousAt.comp (f := fun x : Real => x + 1)
        (g := deBruijnAdjointFunction) hh hshift
    exact (hcompH.neg.div hshift
      (show t + 1 ≠ 0 by linarith [ht.1])).continuousWithinAt
  have hdInt : IntervalIntegrable deBruijnAdjointInitialDerivative volume
      (0 : Real) 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] using hdCont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : Real) ≤ 1 by norm_num) hcont
    (fun t ht => deBruijnAdjointFunction_hasDerivAt_initial ht.1) hdInt
  have hshift :
      (∫ t in (0 : Real)..1, deBruijnAdjointInitialDerivative t) =
        -(∫ u in (1 : Real)..2, deBruijnAdjointFunction u / u) := by
    let q := fun u : Real => deBruijnAdjointFunction u / u
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := q) (a := (0 : Real)) (b := 1) 1
    calc
      (∫ t in (0 : Real)..1, deBruijnAdjointInitialDerivative t) =
          ∫ t in (0 : Real)..1, -q (t + 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        unfold deBruijnAdjointInitialDerivative q
        ring
      _ = -(∫ t in (0 : Real)..1, q (t + 1)) :=
        intervalIntegral.integral_neg
      _ = -(∫ u in (1 : Real)..2, deBruijnAdjointFunction u / u) := by
        rw [hcomp]
        norm_num
        rfl
  rw [hshift] at hftc
  linarith

theorem iwaniecBuchstabScaled_two :
    iwaniecBuchstabScaled 2 = 1 := by
  unfold iwaniecBuchstabScaled
  rw [iwaniecWExtended_two]
  field_simp [iwaniecSieveNormalizationC_pos.ne']
  ring

theorem iwaniecBuchstabInvariant_one_eq_adjoint_zero :
    iwaniecBuchstabInvariant 1 = deBruijnAdjointFunction 0 := by
  unfold iwaniecBuchstabInvariant
  norm_num
  rw [iwaniecBuchstabScaled_two]
  norm_num
  unfold iwaniecAdjointPairPrimitive
  rw [intervalIntegral.integral_congr (f := iwaniecAdjointPairIntegrand)
    (g := fun u : Real => deBruijnAdjointFunction u / u) (by
      intro u hu
      have huIcc : u ∈ Set.Icc (1 : Real) 2 := by
        simpa [Set.uIcc_of_le (by norm_num : (1 : Real) ≤ 2)] using hu
      unfold iwaniecAdjointPairIntegrand
      rw [iwaniecBuchstabFunction_initial huIcc.1 huIcc.2]
      ring)]
  simp only [intervalIntegral.integral_same, sub_zero]
  rw [← deBruijnAdjointFunction_zero]
  exact deBruijnAdjoint_initial_identity

theorem iwaniecBuchstab_limit_value :
    2 / iwaniecSieveNormalizationC =
      Real.exp (-Real.eulerMascheroniConstant) := by
  rw [← deBruijnAdjointFunction_zero]
  rw [← iwaniecBuchstabInvariant_one_eq_adjoint_zero]
  exact iwaniecBuchstabInvariant_one_eq_limit.symm

theorem iwaniecSieveNormalizationC_value :
    iwaniecSieveNormalizationC =
      2 * Real.exp Real.eulerMascheroniConstant := by
  have h := iwaniecBuchstab_limit_value
  have hC : iwaniecSieveNormalizationC ≠ 0 := iwaniecSieveNormalizationC_pos.ne'
  field_simp [hC] at h
  have hexp : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc
    iwaniecSieveNormalizationC = iwaniecSieveNormalizationC * 1 := by ring
    _ = iwaniecSieveNormalizationC *
        (Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp Real.eulerMascheroniConstant) := by rw [hexp]
    _ = (iwaniecSieveNormalizationC *
        Real.exp (-Real.eulerMascheroniConstant)) *
          Real.exp Real.eulerMascheroniConstant := by ring
    _ = 2 * Real.exp Real.eulerMascheroniConstant := by rw [← h]

theorem iwaniecOddSieveSeries_three_value :
    iwaniecOddSieveSeries 3 =
      2 * Real.exp Real.eulerMascheroniConstant - 3 := by
  have h := iwaniecSieveNormalizationC_value
  unfold iwaniecSieveNormalizationC at h
  linarith

theorem iwaniecEvenSieveSeries_explicit
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecEvenSieveSeries s =
      s - 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) := by
  have hsPos : 0 < s - 1 := by linarith
  have htwo := iwaniecEvenSieveSeries_local_formula
    (le_refl (2 : Real)) (by norm_num : (2 : Real) ≤ 4)
  have hs := iwaniecEvenSieveSeries_local_formula hlower hupper
  have hC := iwaniecSieveNormalizationC_value
  have hC' : iwaniecOddSieveSeries 3 + 3 =
      2 * Real.exp Real.eulerMascheroniConstant := by
    simpa [iwaniecSieveNormalizationC] using hC
  unfold iwaniecSieveNormalizationC at htwo hs
  rw [iwaniecEvenSieveSeries_two] at htwo
  rw [Real.log_div (by norm_num : (3 : Real) ≠ 0) hsPos.ne'] at hs
  norm_num at htwo
  rw [hC'] at htwo hs
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveMainMargin -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecNormalizedLowerMain (s : Real) : Real :=
  1 - iwaniecEvenSieveSeries s / s

theorem iwaniecNormalizedLowerMain_explicit
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecNormalizedLowerMain s =
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s := by
  rw [iwaniecNormalizedLowerMain, iwaniecEvenSieveSeries_explicit hlower hupper]
  field_simp [show s ≠ 0 by linarith]
  ring

theorem iwaniecNormalizedLowerMain_pos
    {s : Real} (hlower : 2 < s) (hupper : s ≤ 4) :
    0 < iwaniecNormalizedLowerMain s := by
  rw [iwaniecNormalizedLowerMain_explicit hlower.le hupper]
  exact div_pos
    (mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (Real.log_pos (by linarith : 1 < s - 1)))
    (by linarith)

/-- The explicit quantitative margin at the moving sieve limit used in
Iwaniec 1971, Theorem 2.  It is deliberately stated without an asymptotic
wrapper so the later finite-prime error must fit into a real positive gap. -/
theorem iwaniecNormalizedLowerMain_two_add_margin
    {δ : Real} (hδ : 0 ≤ δ) (hδOne : δ ≤ 1) :
    δ / 3 ≤ iwaniecNormalizedLowerMain (2 + δ) := by
  have hsLower : (2 : Real) ≤ 2 + δ := by linarith
  have hsUpper : (2 : Real) + δ ≤ 4 := by linarith
  rw [iwaniecNormalizedLowerMain_explicit hsLower hsUpper]
  have hlog := Real.le_log_one_add_of_nonneg hδ
  have hgamma : 1 ≤ Real.exp Real.eulerMascheroniConstant := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hdenPos : 0 < 2 + δ := by linarith
  have hauxPos : 0 < δ + 2 := by linarith
  have hscaled :
      4 * δ / (δ + 2) ≤
        2 * Real.exp Real.eulerMascheroniConstant * Real.log (1 + δ) := by
    have htwoExp : (2 : Real) ≤ 2 * Real.exp Real.eulerMascheroniConstant := by
      nlinarith
    have hlogNonneg : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
    calc
      4 * δ / (δ + 2) = 2 * (2 * δ / (δ + 2)) := by ring
      _ ≤ 2 * Real.log (1 + δ) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log (1 + δ) := by
        nlinarith
  have hdenBound : (2 + δ) * (δ + 2) ≤ 9 := by nlinarith
  have hleft : δ / 3 ≤ (4 * δ / (δ + 2)) / (2 + δ) := by
    by_cases hδZero : δ = 0
    · simp [hδZero]
    · have hδPos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδZero)
      rw [div_div]
      apply (div_le_div_iff₀ (by norm_num : (0 : Real) < 3)
        (mul_pos hauxPos hdenPos)).2
      field_simp [hauxPos.ne', hdenPos.ne']
      nlinarith
  calc
    δ / 3 ≤ (4 * δ / (δ + 2)) / (2 + δ) := hleft
    _ ≤ (2 * Real.exp Real.eulerMascheroniConstant * Real.log (1 + δ)) /
        (2 + δ) := div_le_div_of_nonneg_right hscaled hdenPos.le
    _ = 2 * Real.exp Real.eulerMascheroniConstant *
        Real.log ((2 + δ) - 1) / (2 + δ) := by ring_nf

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanIwaniecPrimePoolReduction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def vaughanPrimePool (cutoff : Nat) : Finset Nat :=
  Nat.primesLE cutoff

theorem vaughanPrimePool_prime (cutoff : Nat) :
    ∀ q ∈ vaughanPrimePool cutoff, Nat.Prime q := by
  intro q hq
  exact (Nat.mem_primesLE.mp hq).2

theorem primeStateSmallPart_subset_vaughanPrimePool
    {Q : Finset Nat} {cutoff : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    primeStateSmallPart Q cutoff ⊆ vaughanPrimePool cutoff := by
  intro q hq
  have hdata := Finset.mem_filter.mp hq
  exact Nat.mem_primesLE.mpr ⟨hdata.2, hprime q hdata.1⟩

theorem vaughanPrimePool_avoiding_subset_smallStateAvoiding
    {Q : Finset Nat} {cutoff lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    primeStateAvoidingIndices (vaughanPrimePool cutoff) lower length ⊆
      primeStateAvoidingIndices (primeStateSmallPart Q cutoff)
        lower length := by
  intro index hindex
  have hdata := Finset.mem_filter.mp hindex
  apply Finset.mem_filter.mpr
  refine ⟨hdata.1, ?_⟩
  intro q hq
  exact hdata.2 q (primeStateSmallPart_subset_vaughanPrimePool hprime hq)

theorem vaughanPrimePool_card_le_smallState_card
    {Q : Finset Nat} {cutoff lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (primeStateAvoidingIndices (vaughanPrimePool cutoff)
      lower length).card ≤
      (primeStateAvoidingIndices (primeStateSmallPart Q cutoff)
        lower length).card :=
  Finset.card_le_card
    (vaughanPrimePool_avoiding_subset_smallStateAvoiding hprime)

/-- Vaughan's actual-state reduction with the small part strengthened to the
complete prime pool. -/
theorem vaughanPrimePool_card_sub_largeLoss_le_actualState
    {Q : Finset Nat} {cutoff lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff) :
    (primeStateAvoidingIndices (vaughanPrimePool cutoff)
        lower length).card - Q.card * (length / cutoff + 1) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hpool := vaughanPrimePool_card_le_smallState_card
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length) hprime
  have hlarge := primeStateAvoiding_full_card_lower
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    hprime hcutoff
  omega

/-- Exact final reduction before Iwaniec's quantitative main-tree estimate.
Every term now refers to the standard full prime pool below `cutoff`. -/
theorem vaughanIwaniec_primePool_mainTree_reduction
    {Q : Finset Nat} {cutoff lower length r y : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff)
    (hr : 0 < r) (hy : 1 < y) (hcutoffY : cutoff < y) :
    (length : Real) *
          iwaniecWeightedLowerTreeSum r (iwaniecCubicEvenRestriction y)
            iwaniecReciprocalFactorWeight []
            (iwaniecDescendingFactors (vaughanPrimePool cutoff)) -
        y - (Q.card * (length / cutoff + 1) : Nat) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hpoolPrime := vaughanPrimePool_prime cutoff
  have hpoolLt : ∀ q ∈ vaughanPrimePool cutoff, q < y := by
    intro q hq
    exact (Nat.mem_primesLE.mp hq).1.trans_lt hcutoffY
  have hpoolLower :=
    iwaniecCubic_main_sub_level_le_primeStateAvoiding_card
      (vaughanPrimePool cutoff) lower length r y
      hpoolPrime hr hy hpoolLt
  rw [vaughanIntervalSieve_iwaniecCubic_mainSum_eq_tree] at hpoolLower
  have hpoolCard := vaughanPrimePool_card_le_smallState_card
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length) hprime
  have hlarge := primeStateAvoiding_full_card_lower
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    hprime hcutoff
  let loss := Q.card * (length / cutoff + 1)
  have hsmallAdd :
      (primeStateAvoidingIndices (primeStateSmallPart Q cutoff)
          lower length).card ≤
        (primeStateAvoidingIndices Q lower length).card + loss := by
    dsimp [loss]
    omega
  have hpoolAdd :
      (primeStateAvoidingIndices (vaughanPrimePool cutoff)
          lower length).card ≤
        (primeStateAvoidingIndices Q lower length).card + loss :=
    hpoolCard.trans hsmallAdd
  have hpoolAddReal :
      ((primeStateAvoidingIndices (vaughanPrimePool cutoff)
          lower length).card : Real) ≤
        (primeStateAvoidingIndices Q lower length).card + loss := by
    exact_mod_cast hpoolAdd
  dsimp [loss] at hpoolAddReal
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimePoolEuler -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecListEulerProduct_descendingFactors
    (factors : Finset Nat) :
    iwaniecListEulerProduct iwaniecReciprocalFactorWeight
        (iwaniecDescendingFactors factors) =
      ∏ p ∈ factors, (1 - (p : Real)⁻¹) := by
  let weight := fun p : Nat => 1 - (p : Real)⁻¹
  have hperm := Finset.sort_perm_toList factors
    (fun left right : Nat => right ≤ left)
  unfold iwaniecListEulerProduct iwaniecReciprocalFactorWeight
  change ((iwaniecDescendingFactors factors).map weight).prod = _
  calc
    ((iwaniecDescendingFactors factors).map weight).prod =
        (factors.toList.map weight).prod :=
      List.Perm.prod_eq (hperm.map weight)
    _ = ∏ p ∈ factors, weight p := Finset.prod_map_toList factors weight
    _ = _ := rfl

theorem vaughanPrimePool_euler_eq_mertensProd (cutoff : Nat) :
    iwaniecListEulerProduct iwaniecReciprocalFactorWeight
        (iwaniecDescendingFactors (vaughanPrimePool cutoff)) =
      Erdos696.Mertens.mertensProd cutoff := by
  rw [iwaniecListEulerProduct_descendingFactors]
  simp [vaughanPrimePool, Nat.primesLE_eq_filter_range,
    Erdos696.Mertens.mertensProd, one_div]

theorem vaughanPrimePool_reciprocalSum_eq_mertens
    (cutoff : Nat) :
    (∑ p ∈ vaughanPrimePool cutoff, (p : Real)⁻¹) =
      Erdos696.Mertens.primeReciprocalSum cutoff := by
  simp [vaughanPrimePool, Nat.primesLE_eq_filter_range,
    Erdos696.Mertens.primeReciprocalSum, one_div]

theorem vaughanPrimePool_euler_log_tendsto :
    Filter.Tendsto
      (fun cutoff : Nat =>
        iwaniecListEulerProduct iwaniecReciprocalFactorWeight
          (iwaniecDescendingFactors (vaughanPrimePool cutoff)) *
            Real.log cutoff)
      Filter.atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  simpa only [vaughanPrimePool_euler_eq_mertensProd] using
    Erdos696.Mertens.mertens_equation_15

theorem vaughanPrimePool_reciprocalSum_sub_loglog_tendsto :
    Filter.Tendsto
      (fun cutoff : Nat =>
        (∑ p ∈ vaughanPrimePool cutoff, (p : Real)⁻¹) -
          Real.log (Real.log cutoff))
      Filter.atTop
      (nhds Erdos696.Mertens.meisselMertensConstant) := by
  simpa only [vaughanPrimePool_reciprocalSum_eq_mertens] using
    Erdos696.Mertens.mertens_second_theorem

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecReferencePrimeCutoff -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecReferencePrimeCutoff (K : Nat) : Nat :=
  Nat.nth Nat.Prime (K - 1)

theorem iwaniecReferencePrimePool_subset_cutoff
    {K : Nat} (hK : 0 < K) :
    iwaniecReferencePrimePool K ⊆
      vaughanPrimePool (iwaniecReferencePrimeCutoff K) := by
  intro p hp
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_map.mp hp
  apply Nat.mem_primesLE.mpr
  constructor
  · unfold iwaniecReferencePrimeCutoff
    apply Nat.nth_monotone Nat.infinite_setOf_prime
    omega
  · exact Nat.prime_nth_prime i

theorem vaughanPrimePool_referenceCutoff_card
    {K : Nat} (hK : 0 < K) :
    (vaughanPrimePool (iwaniecReferencePrimeCutoff K)).card = K := by
  unfold vaughanPrimePool iwaniecReferencePrimeCutoff
  rw [Nat.primesLE_eq_filter_range]
  rw [← Nat.count_eq_card_filter_range]
  convert Nat.count_nth_succ_of_infinite Nat.infinite_setOf_prime (K - 1) using 1
  omega

theorem iwaniecReferencePrimePool_eq_vaughanPrimePool
    {K : Nat} (hK : 0 < K) :
    iwaniecReferencePrimePool K =
      vaughanPrimePool (iwaniecReferencePrimeCutoff K) := by
  apply Finset.eq_of_subset_of_card_le
    (iwaniecReferencePrimePool_subset_cutoff hK)
  rw [vaughanPrimePool_referenceCutoff_card hK,
    iwaniecReferencePrimePool_card]

theorem iwaniecReferencePrimePoolEuler_eq_mertensProd
    {K : Nat} (hK : 0 < K) :
    iwaniecReferencePrimePoolEuler K =
      Erdos696.Mertens.mertensProd (iwaniecReferencePrimeCutoff K) := by
  unfold iwaniecReferencePrimePoolEuler iwaniecShiftedSubsetEuler
  rw [iwaniecReferencePrimePool_eq_vaughanPrimePool hK]
  rw [← iwaniecListEulerProduct_descendingFactors]
  rw [vaughanPrimePool_euler_eq_mertensProd]

theorem tendsto_iwaniecReferencePrimeCutoff_atTop :
    Filter.Tendsto iwaniecReferencePrimeCutoff Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.eventually_ge_atTop (B + 1)] with K hK
  unfold iwaniecReferencePrimeCutoff
  have hlower := Nat.add_two_le_nth_prime (K - 1)
  omega

theorem iwaniecReferencePrimePoolEuler_log_tendsto :
    Filter.Tendsto
      (fun K : Nat => iwaniecReferencePrimePoolEuler K *
        Real.log (iwaniecReferencePrimeCutoff K))
      Filter.atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := Erdos696.Mertens.mertens_equation_15.comp
    tendsto_iwaniecReferencePrimeCutoff_atTop
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  rw [iwaniecReferencePrimePoolEuler_eq_mertensProd (by omega : 0 < K)]
  rfl

theorem eventually_iwaniecReferencePrimePoolEuler_log_lower :
    ∀ᶠ K : Nat in Filter.atTop,
      Real.exp (-Real.eulerMascheroniConstant) / 2 <
        iwaniecReferencePrimePoolEuler K *
          Real.log (iwaniecReferencePrimeCutoff K) := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := by dsimp [c]; positivity
  have hmetric := Metric.tendsto_atTop.mp
    iwaniecReferencePrimePoolEuler_log_tendsto (c / 2) (half_pos hc)
  obtain ⟨K₀, hK₀⟩ := hmetric
  filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
  have hdist := hK₀ K hK
  rw [Real.dist_eq] at hdist
  dsimp [c] at hdist ⊢
  by_contra hnot
  push_neg at hnot
  have hlower : Real.exp (-Real.eulerMascheroniConstant) / 2 ≤
      |iwaniecReferencePrimePoolEuler K *
          Real.log (iwaniecReferencePrimeCutoff K) -
        Real.exp (-Real.eulerMascheroniConstant)| := by
    calc
      Real.exp (-Real.eulerMascheroniConstant) / 2 ≤
          Real.exp (-Real.eulerMascheroniConstant) -
            iwaniecReferencePrimePoolEuler K *
              Real.log (iwaniecReferencePrimeCutoff K) := by linarith
      _ = -(iwaniecReferencePrimePoolEuler K *
          Real.log (iwaniecReferencePrimeCutoff K) -
        Real.exp (-Real.eulerMascheroniConstant)) := by ring
      _ ≤ _ := neg_le_abs _
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperSupportReferenceTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Integer strict cutoff containing exactly the first `K` primes. -/
def iwaniecStrictReferenceCutoff (K : Nat) : Nat :=
  if K = 0 then 2 else iwaniecReferencePrimeCutoff K + 1

theorem iwaniecStrictPrimePool_referenceCutoff (K : Nat) :
    iwaniecStrictPrimePool (iwaniecStrictReferenceCutoff K) =
      iwaniecReferencePrimePool K := by
  by_cases hK : K = 0
  · subst K
    have hpool : iwaniecReferencePrimePool 0 = ∅ := by
      apply Finset.card_eq_zero.mp
      exact iwaniecReferencePrimePool_card 0
    simp [iwaniecStrictReferenceCutoff, iwaniecStrictPrimePool_eq_empty (le_refl 2), hpool]
  · have hKPos : 0 < K := Nat.pos_of_ne_zero hK
    rw [iwaniecStrictReferenceCutoff, if_neg hK,
      Nat.cast_add, Nat.cast_one, iwaniecStrictPrimePool_nat_add_one]
    exact (iwaniecReferencePrimePool_eq_vaughanPrimePool hKPos).symm

theorem two_le_iwaniecStrictReferenceCutoff (K : Nat) :
    2 ≤ iwaniecStrictReferenceCutoff K := by
  by_cases hK : K = 0
  · simp [iwaniecStrictReferenceCutoff, hK]
  · rw [iwaniecStrictReferenceCutoff, if_neg hK]
    have hp : 2 ≤ iwaniecReferencePrimeCutoff K :=
      (Nat.prime_nth_prime (K - 1)).two_le
    omega

/-- The quantitative support estimate will be applied to exactly this
`A`-carrier.  Neither an upper bound nor a changed prime pool is used. -/
theorem iwaniecCubicShiftedErrorMass_eq_paperSupportCount
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat)
    (hy : iwaniecStrictReferenceCutoff Q.card ≤ y) :
    iwaniecCubicShiftedErrorMass r y Q =
      (iwaniecPaperSupportCount (2 * r - 1) y
        (iwaniecStrictReferenceCutoff Q.card) : Real) := by
  have hyOne : (1 : Real) < y := by
    exact_mod_cast (show 1 < y by
      have := two_le_iwaniecStrictReferenceCutoff Q.card
      omega)
  have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
  have hnotEven : ¬Even (2 * r - 1) := Nat.not_even_iff_odd.mpr hodd
  rw [iwaniecPaperSupportCount_eq_realTotalCount _ hyOne (by exact_mod_cast hy),
    if_neg hnotEven, iwaniecStrictPrimePool_referenceCutoff,
    iwaniecCubicShiftedErrorMass_eq_realTotalCount hr]

theorem iwaniecPaperA_logRatio
    (rank : Nat) {level z : Real} (hlevel : 1 < level) (hz : 0 < z) :
    iwaniecPaperA rank level (Real.log level / Real.log z) =
      iwaniecPaperSupportCount rank level z := by
  unfold iwaniecPaperA
  have hL : Real.log level ≠ 0 := (Real.log_pos hlevel).ne'
  have hquot : Real.log level / (Real.log level / Real.log z) = Real.log z := by
    by_cases hlogz : Real.log z = 0
    · simp [hlogz]
    · field_simp [hL, hlogz]
  rw [hquot, Real.exp_log hz]

/-- The exact local error mass is the displayed paper `A_(2r-1,y)(s)` at
`s=log y/log z`, with the strict cutoff `z` already matched to the reference
prime state. -/
theorem iwaniecCubicShiftedErrorMass_eq_paperA
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat)
    (hy : iwaniecStrictReferenceCutoff Q.card ≤ y) :
    iwaniecCubicShiftedErrorMass r y Q =
      (iwaniecPaperA (2 * r - 1) y
        (Real.log y / Real.log (iwaniecStrictReferenceCutoff Q.card)) : Real) := by
  have hz : (0 : Real) < iwaniecStrictReferenceCutoff Q.card := by
    exact_mod_cast (show 0 < iwaniecStrictReferenceCutoff Q.card by
      have := two_le_iwaniecStrictReferenceCutoff Q.card
      omega)
  have hyOne : (1 : Real) < y := by
    exact_mod_cast (show 1 < y by
      have := two_le_iwaniecStrictReferenceCutoff Q.card
      omega)
  rw [iwaniecPaperA_logRatio _ hyOne hz]
  exact iwaniecCubicShiftedErrorMass_eq_paperSupportCount hr Q hy

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperARecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperCutoff_le_level
    {level s : Real} (hlevel : 1 < level) (hs : 1 ≤ s) :
    Real.exp (Real.log level / s) ≤ level := by
  calc
    Real.exp (Real.log level / s) ≤ Real.exp (Real.log level) := by
      apply Real.exp_le_exp.mpr
      exact div_le_self (Real.log_pos hlevel).le hs
    _ = level := Real.exp_log (zero_lt_one.trans hlevel)

theorem iwaniecPaperCutoff_prime_cube_lt
    {level s : Real} (hlevel : 1 < level) (hs : 3 ≤ s)
    {p : Nat} (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) :
    (p : Real) ^ 3 < level := by
  have hpData := mem_iwaniecStrictPrimePool.mp hp
  have hpow : (p : Real) ^ 3 < Real.exp (Real.log level / s) ^ 3 :=
    pow_lt_pow_left₀ hpData.2 (by positivity) (by norm_num)
  apply hpow.trans_le
  calc
    Real.exp (Real.log level / s) ^ 3 =
        Real.exp (3 * (Real.log level / s)) := (Real.exp_nat_mul _ 3).symm
    _ ≤ Real.exp (Real.log level) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s)]
      nlinarith [Real.log_pos hlevel]
    _ = level := Real.exp_log (zero_lt_one.trans hlevel)

theorem iwaniecPaperChild_logParameter
    {level : Real} (hlevel : 0 < level) {p : Nat} (hp : p.Prime) :
    Real.log (level / p) / Real.log p = Real.log level / Real.log p - 1 := by
  rw [Real.log_div hlevel.ne' (by exact_mod_cast hp.ne_zero), sub_div,
    div_self hp.log_ne_zero]

/-- The first displayed Lemma 17 recursion with all levels, strict prime
cutoffs and the child parameter `log y/log p - 1` retained literally. -/
theorem iwaniecPaperA_odd_recursion
    (r : Nat) {level s : Real} (hlevel : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperA (2 * r + 1) level s =
      1 + ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperA (2 * r) (level / p) (Real.log level / Real.log p - 1) := by
  classical
  change iwaniecPaperSupportCount (2 * r + 1) level
    (Real.exp (Real.log level / s)) = _
  have hz := iwaniecPaperCutoff_le_level hlevel (by linarith : 1 ≤ s)
  rw [iwaniecPaperSupportCount_odd_recursion r hlevel hz]
  apply congrArg (fun n : Nat => 1 + n)
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpPrime, hpLt⟩ := mem_iwaniecStrictPrimePool.mp hp
  have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hchild : 1 < level / p := by
    rw [lt_div_iff₀ hpPos, one_mul]
    exact hpLt.trans_le hz
  rw [← iwaniecPaperChild_logParameter (zero_lt_one.trans hlevel) hpPrime]
  exact (iwaniecPaperA_logRatio (2 * r) hchild hpPos).symm

/-- Definition-derived correction to the second Lemma 17 display.  The
empty-tuple term `1` has been proved necessary, not silently omitted. -/
theorem iwaniecPaperA_even_recursion_with_unit
    (r : Nat) {level s : Real} (hlevel : 1 < level) (hs : 3 ≤ s) :
    iwaniecPaperA (2 * r + 2) level s =
      1 + ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperA (2 * r + 1) (level / p) (Real.log level / Real.log p - 1) := by
  classical
  change iwaniecPaperSupportCount (2 * r + 2) level
    (Real.exp (Real.log level / s)) = _
  have hz := iwaniecPaperCutoff_le_level hlevel (by linarith : 1 ≤ s)
  rw [iwaniecPaperSupportCount_even_recursion_with_unit r hlevel
    (fun _ hp => iwaniecPaperCutoff_prime_cube_lt hlevel hs hp)]
  apply congrArg (fun n : Nat => 1 + n)
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpPrime, hpLt⟩ := mem_iwaniecStrictPrimePool.mp hp
  have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hchild : 1 < level / p := by
    rw [lt_div_iff₀ hpPos, one_mul]
    exact hpLt.trans_le hz
  rw [← iwaniecPaperChild_logParameter (zero_lt_one.trans hlevel) hpPrime]
  exact (iwaniecPaperA_logRatio (2 * r + 1) hchild hpPos).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperACoarsePrimeTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecStrictPrimeReciprocalSum_le_mertens_floor
    {z level : Real} (hz : z ≤ level) :
    iwaniecStrictPrimeReciprocalSum z ≤
      Erdos696.Mertens.primeReciprocalSum ⌊level⌋₊ := by
  have hsub : iwaniecStrictPrimePool z ⊆ Nat.primesLE ⌊level⌋₊ := by
    intro p hp
    obtain ⟨hprime, hlt⟩ := mem_iwaniecStrictPrimePool.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hlt.le.trans hz), hprime⟩
  unfold iwaniecStrictPrimeReciprocalSum
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : Nat => (p : Real)⁻¹) hsub
    (fun p _hp _hnot => inv_nonneg.mpr (Nat.cast_nonneg p))
  simpa only [Erdos696.Mertens.primeReciprocalSum,
    Nat.primesLE_eq_filter_range, one_div] using hsum

theorem eventually_iwaniecMertens_reciprocal_le_three_loglog :
    ∀ᶠ N : Nat in atTop,
      Erdos696.Mertens.primeReciprocalSum N ≤ 3 * Real.log (Real.log N) := by
  let c := Erdos696.Mertens.meisselMertensConstant
  have hdiff := Erdos696.Mertens.mertens_second_theorem.eventually
    (gt_mem_nhds (show c < c + 1 by linarith))
  have hloglog : Tendsto (fun N : Nat => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hdiff, hloglog.eventually (eventually_ge_atTop (c + 1)),
    hloglog.eventually (eventually_ge_atTop (0 : Real))] with N hN hlarge hnonneg
  linarith

/-- The elementary Mertens bound used in the long-layer tail, uniformly for
every smaller strict prime cutoff.  No effective prime error is asserted. -/
theorem eventually_iwaniecStrictPrimeReciprocalSum_le_three_loglog :
    ∀ᶠ level : Real in atTop, ∀ z : Real, z ≤ level →
      iwaniecStrictPrimeReciprocalSum z ≤ 3 * Real.log (Real.log level) := by
  have hfloor := (tendsto_nat_floor_atTop (α := Real)).eventually
    eventually_iwaniecMertens_reciprocal_le_three_loglog
  filter_upwards [eventually_ge_atTop (3 : Real), hfloor] with level hlevel hM z hz
  have hfloorTwo : 2 ≤ ⌊level⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfloorOne : (1 : Real) < (⌊level⌋₊ : Real) := by exact_mod_cast (show 1 < ⌊level⌋₊ by omega)
  have hlog : Real.log (⌊level⌋₊ : Real) ≤ Real.log level :=
    Real.log_le_log (zero_lt_one.trans hfloorOne) (Nat.floor_le (by linarith))
  have hloglog : Real.log (Real.log (⌊level⌋₊ : Real)) ≤ Real.log (Real.log level) :=
    Real.log_le_log (Real.log_pos hfloorOne) hlog
  exact (iwaniecStrictPrimeReciprocalSum_le_mertens_floor hz).trans
    (hM.trans (mul_le_mul_of_nonneg_left hloglog (by norm_num)))

theorem eventually_iwaniecPaperSupportCount_short_long_loglog
    : ∀ᶠ level : Real in atTop, ∀ rank K : Nat, ∀ z : Real,
      1 ≤ z → z ≤ level →
      6 * Real.log (Real.log level) ≤ (K + 1 : Nat) →
      (iwaniecPaperSupportCount rank level z : Real) ≤
        3 * z ^ K + 2 * level * (3 * Real.log (Real.log level)) ^ K / K.factorial := by
  filter_upwards [eventually_iwaniecStrictPrimeReciprocalSum_le_three_loglog,
    eventually_ge_atTop (1 : Real)] with level hM hlevel
  intro rank K z hz hzLevel hK
  have hrecip := hM z hzLevel
  have hrecipNonneg : 0 ≤ iwaniecStrictPrimeReciprocalSum z := by
    unfold iwaniecStrictPrimeReciprocalSum
    exact Finset.sum_nonneg (fun p _hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hthreshold : 2 * iwaniecStrictPrimeReciprocalSum z ≤ (K + 1 : Nat) := by
    linarith
  have hbound := iwaniecPaperSupportCount_short_long_bound rank K
    (by linarith : 0 ≤ level) hz hthreshold
  apply hbound.trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrecipNonneg hrecip K)
    (by positivity)

/-- Quantitative far-cutoff bound, uniform in the rank, with exactly the
short/long split used in Theorem 5. -/
theorem eventually_iwaniecPaperA_short_long_loglog :
    ∀ᶠ level : Real in atTop, ∀ rank K : Nat, ∀ s : Real,
      1 ≤ s → 6 * Real.log (Real.log level) ≤ (K + 1 : Nat) →
      (iwaniecPaperA rank level s : Real) ≤
        3 * Real.exp ((K : Real) * Real.log level / s) +
          2 * level * (3 * Real.log (Real.log level)) ^ K / K.factorial := by
  filter_upwards [eventually_iwaniecPaperSupportCount_short_long_loglog,
    eventually_gt_atTop (1 : Real)] with level hbound hlevel
  intro rank K s hs hK
  have hz : 1 ≤ Real.exp (Real.log level / s) :=
    Real.one_le_exp_iff.mpr (div_nonneg (Real.log_pos hlevel).le (by linarith))
  have h := hbound rank K (Real.exp (Real.log level / s)) hz
    (iwaniecPaperCutoff_le_level hlevel hs) hK
  have hexp : Real.exp (Real.log level / s) ^ K =
      Real.exp ((K : Real) * Real.log level / s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at h
  exact h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAStirlingTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecFactorial_ge_stirling_power (n : Nat) (hn : 0 < n) :
    ((n : Real) / Real.exp 1) ^ n ≤ (n.factorial : Real) := by
  have hnPos : (0 : Real) < n := by exact_mod_cast hn
  have heN : Real.exp (n : Real) = Real.exp 1 ^ n := by
    simpa using Real.exp_nat_mul (1 : Real) n
  calc
    ((n : Real) / Real.exp 1) ^ n =
        Real.exp ((n : Real) * Real.log n - n) := by
      rw [div_pow, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hnPos, heN]
    _ ≤ Real.exp (Real.log (n.factorial : Real)) := Real.exp_le_exp.mpr
      (Erdos696.Mertens.log_factorial_ge n hn)
    _ = (n.factorial : Real) := Real.exp_log (by exact_mod_cast Nat.factorial_pos n)

theorem iwaniecFactorialTerm_le_stirling_power
    {M : Real} (hM : 0 ≤ M) (n : Nat) (hn : 0 < n) :
    iwaniecFactorialTerm M n ≤ (Real.exp 1 * M / n) ^ n := by
  have hnPos : (0 : Real) < n := by exact_mod_cast hn
  have hdenPos : 0 < ((n : Real) / Real.exp 1) ^ n := by positivity
  have hbound := div_le_div_of_nonneg_left (pow_nonneg hM n) hdenPos
    (iwaniecFactorial_ge_stirling_power n hn)
  change iwaniecFactorialTerm M n ≤ _ at hbound
  calc
    iwaniecFactorialTerm M n ≤ M ^ n / ((n : Real) / Real.exp 1) ^ n := hbound
    _ = (Real.exp 1 * M / n) ^ n := by
      rw [← div_pow]
      congr 1
      field_simp

theorem eventually_iwaniecMertens_reciprocal_le_const_loglog
    {c : Real} (hc : 1 < c) :
    ∀ᶠ N : Nat in atTop,
      Erdos696.Mertens.primeReciprocalSum N ≤ c * Real.log (Real.log N) := by
  let fixedValue := Erdos696.Mertens.meisselMertensConstant
  have hdiff := Erdos696.Mertens.mertens_second_theorem.eventually
    (gt_mem_nhds (show fixedValue < fixedValue + 1 by linarith))
  have hloglog : Tendsto (fun N : Nat => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hdiff,
    hloglog.eventually (eventually_ge_atTop ((fixedValue + 1) / (c - 1)))] with N hN hlarge
  have hscaled := (div_le_iff₀ (by linarith : 0 < c - 1)).1 hlarge
  linarith

theorem eventually_iwaniecStrictPrimeReciprocalSum_le_const_loglog
    {c : Real} (hc : 1 < c) :
    ∀ᶠ level : Real in atTop, ∀ z : Real, z ≤ level →
      iwaniecStrictPrimeReciprocalSum z ≤ c * Real.log (Real.log level) := by
  have hfloor := (tendsto_nat_floor_atTop (α := Real)).eventually
    (eventually_iwaniecMertens_reciprocal_le_const_loglog hc)
  filter_upwards [eventually_ge_atTop (3 : Real), hfloor] with level hlevel hM z hz
  have hfloorTwo : 2 ≤ ⌊level⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfloorOne : (1 : Real) < (⌊level⌋₊ : Real) := by exact_mod_cast (show 1 < ⌊level⌋₊ by omega)
  have hlog : Real.log (⌊level⌋₊ : Real) ≤ Real.log level :=
    Real.log_le_log (zero_lt_one.trans hfloorOne) (Nat.floor_le (by linarith))
  have hloglog : Real.log (Real.log (⌊level⌋₊ : Real)) ≤ Real.log (Real.log level) :=
    Real.log_le_log (Real.log_pos hfloorOne) hlog
  exact (iwaniecStrictPrimeReciprocalSum_le_mertens_floor hz).trans
    (hM.trans (mul_le_mul_of_nonneg_left hloglog (by linarith)))

theorem eventually_iwaniecExp_mul_primeReciprocal_le_three_loglog :
    ∀ᶠ level : Real in atTop, ∀ z : Real, z ≤ level →
      Real.exp 1 * iwaniecStrictPrimeReciprocalSum z ≤ 3 * Real.log (Real.log level) := by
  have hc : (1 : Real) < 3 / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1), one_mul]
    exact Real.exp_one_lt_three
  filter_upwards [eventually_iwaniecStrictPrimeReciprocalSum_le_const_loglog hc]
    with level hlevel z hz
  have hscaled := mul_le_mul_of_nonneg_left (hlevel z hz) (Real.exp_pos 1).le
  have he : Real.exp 1 * (3 / Real.exp 1 * Real.log (Real.log level)) =
      3 * Real.log (Real.log level) := by field_simp
  rwa [he] at hscaled

/-- The literal short/long bound after Stirling, with the source's fixedValue
`3 log log y` in the long-layer base.  The integer splitting threshold is
still explicit, so later rounding of `xi_1` cannot change the carrier. -/
theorem eventually_iwaniecPaperA_stirling_short_long_bound :
    ∀ᶠ level : Real in atTop, ∀ rank K : Nat, ∀ s : Real,
      0 < K → 1 ≤ s → 6 * Real.log (Real.log level) ≤ (K + 1 : Nat) →
      (iwaniecPaperA rank level s : Real) ≤
        3 * Real.exp ((K : Real) * Real.log level / s) +
          2 * level * (3 * Real.log (Real.log level) / K) ^ K := by
  filter_upwards [eventually_iwaniecExp_mul_primeReciprocal_le_three_loglog,
    eventually_gt_atTop (1 : Real)] with level hM hlevel
  intro rank K s hK hs hthreshold
  let z := Real.exp (Real.log level / s)
  have hzOne : 1 ≤ z := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_pos hlevel).le (by linarith))
  have hzLevel : z ≤ level := iwaniecPaperCutoff_le_level hlevel hs
  let M := iwaniecStrictPrimeReciprocalSum z
  have hMNonneg : 0 ≤ M := by
    exact Finset.sum_nonneg (fun p _hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  have heM : Real.exp 1 * M ≤ 3 * Real.log (Real.log level) := hM z hzLevel
  have hMLe : M ≤ 3 * Real.log (Real.log level) := by
    have he : 1 ≤ Real.exp 1 := by have := Real.exp_one_gt_two; linarith
    nlinarith
  have hcount := iwaniecPaperSupportCount_short_long_bound rank K
    (zero_le_one.trans hlevel.le)
    hzOne (by change 2 * M ≤ (K + 1 : Nat); linarith)
  have htail := iwaniecFactorialTerm_le_stirling_power hMNonneg K hK
  have hKPos : (0 : Real) < K := by exact_mod_cast hK
  have hbase := div_le_div_of_nonneg_right heM hKPos.le
  have hbaseNonneg : 0 ≤ Real.exp 1 * M / K := by positivity
  have hpower := pow_le_pow_left₀ hbaseNonneg hbase K
  have hscaled := mul_le_mul_of_nonneg_left (htail.trans hpower)
    (by positivity : (0 : Real) ≤ 2 * level)
  have hzPower : z ^ K = Real.exp ((K : Real) * Real.log level / s) := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hzPower] at hcount
  change (iwaniecPaperA rank level s : Real) ≤
    3 * Real.exp ((K : Real) * Real.log level / s) + 2 * level * M ^ K / K.factorial at hcount
  unfold iwaniecFactorialTerm at hscaled
  have htailScaled : 2 * level * M ^ K / K.factorial ≤
      2 * level * (3 * Real.log (Real.log level) / K) ^ K := by
    simpa only [mul_div_assoc] using hscaled
  exact hcount.trans (add_le_add le_rfl htailScaled)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBonferroniScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

def smallPrimePool (N : ℝ) : Finset ℕ :=
  (iwaniecStrictPrimePool (z N + 1)).filter fun p => (p : ℝ) ≤ z N

def bonferroniRank (N : ℝ) : ℕ :=
  Nat.ceil (50 * L N) + 1

@[simp]
theorem mem_smallPrimePool {N : ℝ} {p : ℕ} :
    p ∈ smallPrimePool N ↔ p.Prime ∧ (p : ℝ) ≤ z N := by
  simp only [smallPrimePool, Finset.mem_filter, mem_iwaniecStrictPrimePool]
  constructor
  · rintro ⟨⟨hp, _⟩, hpz⟩
    exact ⟨hp, hpz⟩
  · rintro ⟨hp, hpz⟩
    exact ⟨⟨hp, lt_of_le_of_lt hpz (lt_add_one _)⟩, hpz⟩

theorem smallPrimePool_reciprocalMass_le (N : ℝ) :
    corridorPrimeReciprocalMass (smallPrimePool N) ≤
      iwaniecStrictPrimeReciprocalSum (z N + 1) := by
  unfold corridorPrimeReciprocalMass iwaniecStrictPrimeReciprocalSum smallPrimePool
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => by positivity)

theorem eventually_z_add_one_le_self :
    ∀ᶠ N : ℝ in atTop, z N + 1 ≤ N := by
  filter_upwards [eventually_large_domain, eventually_ge_atTop (4 : ℝ)] with N hdom hN4
  have hN : 1 ≤ N := hdom.1.le
  have hL : 1 ≤ L N := hdom.2.2
  have hu : 0 < u N := by unfold u; positivity
  have hexponent : 1 / u N ≤ (1 / 2 : ℝ) := by
    unfold u
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * L N)]
    nlinarith
  have hzsqrt : z N ≤ Real.sqrt N := by
    unfold z
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN hexponent
  have hsqrt : Real.sqrt N ≤ N / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  linarith

theorem eventually_smallPrimePool_reciprocalMass_le_three_L :
    ∀ᶠ N : ℝ in atTop,
      corridorPrimeReciprocalMass (smallPrimePool N) ≤ 3 * L N := by
  filter_upwards [eventually_iwaniecStrictPrimeReciprocalSum_le_three_loglog,
    eventually_z_add_one_le_self] with N hM hz
  exact (smallPrimePool_reciprocalMass_le N).trans (hM (z N + 1) hz)

theorem eventually_bonferroni_tail_threshold :
    ∀ᶠ N : ℝ in atTop,
      2 * corridorPrimeReciprocalMass (smallPrimePool N) ≤
        (2 * bonferroniRank N + 1 : ℕ) := by
  filter_upwards [eventually_large_domain,
    eventually_smallPrimePool_reciprocalMass_le_three_L] with N hdom hmass
  have hceil : 50 * L N ≤ (Nat.ceil (50 * L N) : ℝ) := Nat.le_ceil _
  unfold bonferroniRank
  push_cast
  nlinarith

theorem eventually_smallPrimePool_tail_le_twice_first :
    ∀ᶠ N : ℝ in atTop,
      corridorPowersetTailMass (smallPrimePool N) (2 * bonferroniRank N) ≤
        2 * iwaniecFactorialTerm
          (corridorPrimeReciprocalMass (smallPrimePool N))
          (2 * bonferroniRank N) := by
  filter_upwards [eventually_bonferroni_tail_threshold] with N hthreshold
  exact corridorPowersetTailMass_le_twice_first
    (smallPrimePool N) (2 * bonferroniRank N) hthreshold

theorem eventually_two_tenth_pow_cutoff_le_ell_inv_pow :
    ∀ᶠ N : ℝ in atTop,
      2 * (1 / 10 : ℝ) ^ (2 * bonferroniRank N) ≤
        (ell N)⁻¹ ^ 200 := by
  let delta : ℝ := -Real.log (1 / 10 : ℝ) - 2
  have hexpTwo : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hpos : 0 < (3 - Real.exp 1) * (3 + Real.exp 1) := by
      apply mul_pos
      · exact sub_pos.mpr Real.exp_one_lt_three
      · linarith [Real.exp_pos 1]
    nlinarith
  have hlogTen : 2 < Real.log 10 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 hexpTwo
  have hlogTenth : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hdelta : 0 < delta := by
    dsimp [delta]
    rw [hlogTenth]
    linarith
  have hlarge := L_tendsto.eventually_ge_atTop
    (Real.log 2 / (100 * delta))
  filter_upwards [eventually_large_domain, hlarge] with N hdom hLlarge
  have hellPos : 0 < ell N := zero_lt_one.trans_le hdom.2.1
  have hLPos : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hcutoff : 100 * L N ≤ (2 * bonferroniRank N : ℕ) := by
    have hceil : 50 * L N ≤ (Nat.ceil (50 * L N) : ℝ) := Nat.le_ceil _
    unfold bonferroniRank
    push_cast
    linarith
  have habsorb : Real.log 2 ≤ 100 * delta * L N := by
    have hden : 0 < 100 * delta := by positivity
    have hscaled := (div_le_iff₀ hden).mp hLlarge
    nlinarith
  have hlogTenthNeg : Real.log (1 / 10 : ℝ) = -(2 + delta) := by
    dsimp [delta]
    ring
  have hexponent : Real.log 2 +
      (2 * bonferroniRank N : ℕ) * Real.log (1 / 10 : ℝ) ≤
        -200 * L N := by
    rw [hlogTenthNeg]
    have hscaled := mul_le_mul_of_nonneg_right hcutoff
      (by positivity : (0 : ℝ) ≤ 2 + delta)
    push_cast at hscaled
    nlinarith
  have hleft : 2 * (1 / 10 : ℝ) ^ (2 * bonferroniRank N) =
      Real.exp (Real.log 2 +
        (2 * bonferroniRank N : ℕ) * Real.log (1 / 10 : ℝ)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 10)]
  have hright : (ell N)⁻¹ ^ 200 = Real.exp (-200 * L N) := by
    calc
      (ell N)⁻¹ ^ 200 = Real.exp (-L N) ^ 200 := by
        rw [Real.exp_neg, exp_L hellPos]
      _ = Real.exp ((200 : ℝ) * (-L N)) :=
        (Real.exp_nat_mul (-L N) 200).symm
      _ = Real.exp (-200 * L N) := by congr 1; ring
  rw [hleft, hright]
  exact Real.exp_le_exp.mpr hexponent

theorem eventually_smallPrimePool_tail_le_ell_inv_pow :
    ∀ᶠ N : ℝ in atTop,
      corridorPowersetTailMass (smallPrimePool N) (2 * bonferroniRank N) ≤
        (ell N)⁻¹ ^ 200 := by
  filter_upwards [eventually_large_domain,
    eventually_smallPrimePool_reciprocalMass_le_three_L,
    eventually_smallPrimePool_tail_le_twice_first,
    eventually_two_tenth_pow_cutoff_le_ell_inv_pow] with N hdom hmass htail hpower
  let M := corridorPrimeReciprocalMass (smallPrimePool N)
  let K := 2 * bonferroniRank N
  have hM : 0 ≤ M := by
    dsimp [M, corridorPrimeReciprocalMass]
    positivity
  have hK : 0 < K := by dsimp [K, bonferroniRank]; omega
  have hceil : 50 * L N ≤ (Nat.ceil (50 * L N) : ℝ) := Nat.le_ceil _
  have hKlower : 100 * L N ≤ (K : ℝ) := by
    dsimp [K, bonferroniRank]
    push_cast
    linarith
  have heM : Real.exp 1 * M ≤ 9 * L N := by
    have hscaled := mul_le_mul_of_nonneg_left hmass (Real.exp_pos 1).le
    have he := Real.exp_one_lt_three.le
    nlinarith
  have hbase : Real.exp 1 * M / (K : ℝ) ≤ (1 / 10 : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hK)).2
    nlinarith
  have hstirling := iwaniecFactorialTerm_le_stirling_power hM K hK
  have hbaseNonneg : 0 ≤ Real.exp 1 * M / (K : ℝ) := by positivity
  have hfirst : iwaniecFactorialTerm M K ≤ (1 / 10 : ℝ) ^ K :=
    hstirling.trans (pow_le_pow_left₀ hbaseNonneg hbase K)
  have htwice := mul_le_mul_of_nonneg_left hfirst (by norm_num : (0 : ℝ) ≤ 2)
  exact htail.trans (htwice.trans hpower)

end

end Erdos1212Kernel.CorridorScale
end
