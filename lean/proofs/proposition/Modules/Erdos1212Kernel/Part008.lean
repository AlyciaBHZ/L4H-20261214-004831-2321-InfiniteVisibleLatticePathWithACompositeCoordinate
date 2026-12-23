import Erdos1212Kernel.Part007
import Mathlib
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Erdos1212Kernel.IwaniecSieveGeometricDecay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


def iwaniecBaseProfile (s : Real) : Real :=
  iwaniecGTwo s * s⁻¹ * Real.exp s

def iwaniecBaseProfileSet : Set Real :=
  iwaniecBaseProfile '' Set.Icc (2 : Real) 4

noncomputable def iwaniecBaseA : Real :=
  sSup iwaniecBaseProfileSet

theorem iwaniecBaseProfileSet_nonempty :
    iwaniecBaseProfileSet.Nonempty := by
  exact ⟨iwaniecBaseProfile 2, 2, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem iwaniecBaseProfile_nonneg
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 4) :
    0 ≤ iwaniecBaseProfile s := by
  unfold iwaniecBaseProfile
  exact mul_nonneg
    (mul_nonneg (iwaniecGTwo_nonneg hs.1 hs.2) (inv_nonneg.mpr (by linarith [hs.1])))
    (le_of_lt (Real.exp_pos s))

theorem iwaniecBaseProfile_le_explicit
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 4) :
    iwaniecBaseProfile s ≤
      (3 * Real.log 3) * (2 : Real)⁻¹ * Real.exp 4 := by
  unfold iwaniecBaseProfile
  have hgLower := iwaniecGTwo_nonneg hs.1 hs.2
  have hgUpper := iwaniecGTwo_le_three_mul_log_three hs.1
  have hsPos : (0 : Real) < s := by linarith [hs.1]
  have hinv : s⁻¹ ≤ (2 : Real)⁻¹ :=
    (inv_le_inv₀ hsPos (by norm_num)).2 hs.1
  have hlog : 0 ≤ (3 : Real) * Real.log 3 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hexp := Real.exp_le_exp.mpr hs.2
  calc
    iwaniecGTwo s * s⁻¹ * Real.exp s ≤
        (3 * Real.log 3) * s⁻¹ * Real.exp s := by
      gcongr
    _ ≤ (3 * Real.log 3) * (2 : Real)⁻¹ * Real.exp s := by
      gcongr
    _ ≤ (3 * Real.log 3) * (2 : Real)⁻¹ * Real.exp 4 := by
      gcongr

theorem iwaniecBaseProfileSet_bddAbove :
    BddAbove iwaniecBaseProfileSet := by
  refine ⟨(3 * Real.log 3) * (2 : Real)⁻¹ * Real.exp 4, ?_⟩
  intro value hvalue
  obtain ⟨s, hs, rfl⟩ := hvalue
  exact iwaniecBaseProfile_le_explicit hs

theorem iwaniecBaseProfile_le_baseA
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 4) :
    iwaniecBaseProfile s ≤ iwaniecBaseA := by
  unfold iwaniecBaseA
  exact le_csSup iwaniecBaseProfileSet_bddAbove ⟨s, hs, rfl⟩

theorem iwaniecBaseA_nonneg : 0 ≤ iwaniecBaseA := by
  have hle := iwaniecBaseProfile_le_baseA
    (s := (2 : Real)) ⟨by norm_num, by norm_num⟩
  exact (iwaniecBaseProfile_nonneg
    (s := (2 : Real)) ⟨by norm_num, by norm_num⟩).trans hle

/-- The defining base inequality for `a` in Iwaniec 1971, Lemma 4. -/
theorem iwaniecGTwo_le_baseA_mul
    {s : Real} (hlower : 2 ≤ s) :
    iwaniecGTwo s ≤ iwaniecBaseA * s * Real.exp (-s) := by
  by_cases hupper : s ≤ 4
  · have hprofile := iwaniecBaseProfile_le_baseA
      (s := s) ⟨hlower, hupper⟩
    have hscale : 0 ≤ s * Real.exp (-s) := by positivity
    have hscaled := mul_le_mul_of_nonneg_right hprofile hscale
    have hs : s ≠ 0 := by linarith
    have hexp : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add]
      simp
    unfold iwaniecBaseProfile at hscaled
    calc
      iwaniecGTwo s =
          (iwaniecGTwo s * s⁻¹ * Real.exp s) *
            (s * Real.exp (-s)) := by
        symm
        calc
          (iwaniecGTwo s * s⁻¹ * Real.exp s) *
              (s * Real.exp (-s)) =
            iwaniecGTwo s * (s⁻¹ * s) *
              (Real.exp s * Real.exp (-s)) := by ring
          _ = iwaniecGTwo s := by
            rw [inv_mul_cancel₀ hs, hexp]
            ring
      _ ≤ iwaniecBaseA * (s * Real.exp (-s)) := hscaled
      _ = _ := by ring
  · rw [iwaniecGTwo_eq_zero_of_four_le (by linarith)]
    exact mul_nonneg
      (mul_nonneg iwaniecBaseA_nonneg (by linarith))
      (le_of_lt (Real.exp_pos _))

theorem intervalIntegral_exp_one_sub
    {a b : Real} :
    (∫ t in a..b, Real.exp (1 - t)) =
      Real.exp (1 - a) - Real.exp (1 - b) := by
  let primitive := fun t : Real => -Real.exp (1 - t)
  have hderiv : ∀ t : Real,
      HasDerivAt primitive (Real.exp (1 - t)) t := by
    intro t
    dsimp [primitive]
    have h := ((hasDerivAt_const t (1 : Real)).sub (hasDerivAt_id t)).exp.neg
    simp only [Pi.sub_apply, id_eq] at h
    convert h using 1 <;> ring
  have hint : IntervalIntegrable (fun t : Real => Real.exp (1 - t)) volume a b :=
    (by fun_prop : Continuous fun t : Real => Real.exp (1 - t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ht => hderiv t) hint]
  dsimp [primitive]
  ring

theorem intervalIntegral_exp_one_sub_le
    {a b : Real} (hab : a ≤ b) :
    (∫ t in a..b, Real.exp (1 - t)) ≤ Real.exp (1 - a) := by
  rw [intervalIntegral_exp_one_sub]
  exact sub_le_self _ (le_of_lt (Real.exp_pos _))

theorem intervalIntegral_one_div_sub_one
    {s : Real} (hlower : 1 < s) (hupper : s ≤ 4) :
    (∫ t in s..(4 : Real), (1 : Real) / (t - 1)) =
      Real.log (3 / (s - 1)) := by
  let primitive := fun t : Real => Real.log (t - 1)
  have hderiv : ∀ t ∈ Set.uIcc s (4 : Real),
      HasDerivAt primitive ((1 : Real) / (t - 1)) t := by
    intro t ht
    have htBounds : t ∈ Set.Icc s (4 : Real) := by
      simpa [Set.uIcc_of_le hupper] using ht
    have htNe : t - 1 ≠ 0 := by linarith [htBounds.1]
    dsimp [primitive]
    simpa [one_div] using ((hasDerivAt_id t).sub_const 1).log htNe
  have hint : IntervalIntegrable (fun t : Real => (1 : Real) / (t - 1))
      volume s 4 := by
    have hcont : ContinuousOn (fun t : Real => (1 : Real) / (t - 1))
        (Set.Icc s (4 : Real)) := by
      have hsub : ContinuousOn (fun t : Real => t - 1)
          (Set.Icc s (4 : Real)) := by fun_prop
      apply continuousOn_const.div hsub
      intro t ht
      linarith [ht.1]
    have hc : ContinuousOn (fun t : Real => (1 : Real) / (t - 1))
        (Set.uIcc s (4 : Real)) := by
      rw [Set.uIcc_of_le hupper]
      exact hcont
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [primitive]
  rw [show (4 : Real) - 1 = 3 by norm_num, ← Real.log_div
    (by norm_num : (3 : Real) ≠ 0) (by linarith : s - 1 ≠ 0)]

theorem iwaniecGEven_succ_decompose_at_four
    (n : Nat) {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecGEven (n + 1) s =
      iwaniecGEven (n + 1) 4 +
        iwaniecGOdd n 3 * Real.log (3 / (s - 1)) := by
  let upper : Real := 6 + 2 * n
  let actual := fun t : Real => iwaniecGOdd n (t - 1) / (t - 1)
  have hn : (0 : Real) ≤ n := by positivity
  have hfourUpper : (4 : Real) ≤ upper := by
    dsimp [upper]
    linarith
  have hsUpper : s ≤ upper := hupper.trans hfourUpper
  have hactualCont : ContinuousOn actual (Set.Icc s upper) := by
    have hodd := (iwaniecGEven_GOdd_continuousOn n).2
    have hshift : ContinuousOn (fun t : Real => iwaniecGOdd n (t - 1))
        (Set.Icc s upper) := by
      have hsub : ContinuousOn (fun t : Real => t - 1)
          (Set.Icc s upper) := by fun_prop
      apply hodd.comp hsub
      intro t ht
      change t - 1 ∈ Set.Icc (1 : Real) (5 + 2 * n)
      constructor
      · linarith [ht.1]
      · dsimp [upper] at ht ⊢
        linarith [ht.2]
    dsimp [actual]
    have hsub : ContinuousOn (fun t : Real => t - 1)
        (Set.Icc s upper) := by fun_prop
    apply hshift.div hsub
    intro t ht
    change t - 1 ≠ 0
    linarith [ht.1]
  have hsplit : (∫ t in s..upper, actual t) =
      (∫ t in s..(4 : Real), actual t) + ∫ t in (4 : Real)..upper, actual t := by
    have hsFourInt : IntervalIntegrable actual volume s 4 := by
      have hc : ContinuousOn actual (Set.uIcc s (4 : Real)) := by
        rw [Set.uIcc_of_le hupper]
        apply hactualCont.mono
        intro t ht
        exact ⟨ht.1, ht.2.trans hfourUpper⟩
      exact hc.intervalIntegrable
    have hFourUpperInt : IntervalIntegrable actual volume 4 upper := by
      have hc : ContinuousOn actual (Set.uIcc (4 : Real) upper) := by
        rw [Set.uIcc_of_le hfourUpper]
        apply hactualCont.mono
        intro t ht
        exact ⟨hupper.trans ht.1, ht.2⟩
      exact hc.intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals
      hsFourInt hFourUpperInt).symm
  have hconstant : (∫ t in s..(4 : Real), actual t) =
      iwaniecGOdd n 3 * Real.log (3 / (s - 1)) := by
    calc
      (∫ t in s..(4 : Real), actual t) =
          ∫ t in s..(4 : Real), iwaniecGOdd n 3 * ((1 : Real) / (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htBounds : t ∈ Set.Icc s (4 : Real) := by
          simpa [Set.uIcc_of_le hupper] using ht
        have hoddConst := iwaniecGOdd_of_le_three n (s := t - 1) (by
          linarith [htBounds.2])
        dsimp [actual]
        rw [hoddConst]
        ring
      _ = iwaniecGOdd n 3 *
          (∫ t in s..(4 : Real), (1 : Real) / (t - 1)) := by
        rw [intervalIntegral.integral_const_mul]
      _ = _ := by rw [intervalIntegral_one_div_sub_one (by linarith) hupper]
  rw [iwaniecGEven_succ n hsUpper, iwaniecGEven_succ n hfourUpper]
  dsimp [upper, actual] at hsplit hconstant ⊢
  linarith

theorem three_le_mul_exp_three_sub
    {s : Real} (hlower : 1 ≤ s) (hupper : s ≤ 3) :
    3 ≤ s * Real.exp (3 - s) := by
  have hsPos : 0 < s := by linarith
  have hxPos : 0 < (3 : Real) / s := div_pos (by norm_num) hsPos
  have hlogUpper := Real.log_le_sub_one_of_pos hxPos
  have hratio : (3 : Real) / s - 1 ≤ 3 - s := by
    field_simp [hsPos.ne']
    nlinarith
  have hlog : Real.log ((3 : Real) / s) ≤ 3 - s := hlogUpper.trans hratio
  have hexp : (3 : Real) / s ≤ Real.exp (3 - s) := by
    rw [← Real.exp_log hxPos]
    exact Real.exp_le_exp.mpr hlog
  have hscaled := mul_le_mul_of_nonneg_left hexp (le_of_lt hsPos)
  field_simp [hsPos.ne'] at hscaled
  nlinarith

theorem iwaniecGOdd_integral_le_of_even_bound
    (n : Nat) {C s : Real} (hC : 0 ≤ C) (hs : 3 ≤ s)
    (hbound : ∀ u : Real, 2 ≤ u →
      iwaniecGEven n u ≤ C * u * Real.exp (-u)) :
    iwaniecGOdd n s ≤ C * Real.exp (1 - s) := by
  by_cases hupper : s ≤ 5 + 2 * (n : Real)
  ·
    let upper : Real := 5 + 2 * n
    let actual := fun t : Real => iwaniecGEven n (t - 1) / (t - 1)
    let majorant := fun t : Real => C * Real.exp (1 - t)
    have hactualCont : ContinuousOn actual (Set.Icc s upper) := by
      have heven := (iwaniecGEven_GOdd_continuousOn n).1
      have hshift : ContinuousOn (fun t : Real => iwaniecGEven n (t - 1))
          (Set.Icc s upper) := by
        have hsub : ContinuousOn (fun t : Real => t - 1)
            (Set.Icc s upper) := by fun_prop
        apply heven.comp hsub
        intro t ht
        change t - 1 ∈ Set.Icc (2 : Real) (4 + 2 * n)
        constructor
        · linarith [ht.1]
        · dsimp [upper] at ht ⊢
          linarith [ht.2]
      dsimp [actual]
      have hsub : ContinuousOn (fun t : Real => t - 1)
          (Set.Icc s upper) := by fun_prop
      apply hshift.div hsub
      intro t ht
      change t - 1 ≠ 0
      linarith [ht.1]
    have hmajorantCont : ContinuousOn majorant (Set.Icc s upper) := by
      dsimp [majorant]
      fun_prop
    have hmono :
        (∫ t in s..upper, actual t) ≤ ∫ t in s..upper, majorant t := by
      have hactualInt : IntervalIntegrable actual volume s upper := by
        have hc : ContinuousOn actual (Set.uIcc s upper) := by
          rw [Set.uIcc_of_le hupper]
          exact hactualCont
        exact hc.intervalIntegrable
      have hmajorantInt : IntervalIntegrable majorant volume s upper := by
        have hc : ContinuousOn majorant (Set.uIcc s upper) := by
          rw [Set.uIcc_of_le hupper]
          exact hmajorantCont
        exact hc.intervalIntegrable
      apply intervalIntegral.integral_mono_on hupper
        hactualInt hmajorantInt
      intro t ht
      have htPos : 0 < t - 1 := by linarith [ht.1]
      have hpoint := hbound (t - 1) (by linarith [ht.1])
      dsimp [actual, majorant]
      apply (div_le_iff₀ htPos).2
      have hexpEq : Real.exp (-(t - 1)) = Real.exp (1 - t) := by ring_nf
      rw [hexpEq] at hpoint
      nlinarith
    calc
      iwaniecGOdd n s = ∫ t in s..upper, actual t := by
        simpa [upper, actual] using iwaniecGOdd_of_three_le n hs hupper
      _ ≤ ∫ t in s..upper, majorant t := hmono
      _ = C * (∫ t in s..upper, Real.exp (1 - t)) := by
        dsimp [majorant]
        rw [intervalIntegral.integral_const_mul]
      _ ≤ C * Real.exp (1 - s) := by
        gcongr
        exact intervalIntegral_exp_one_sub_le hupper
  · rw [iwaniecGOdd_eq_zero n (le_of_not_ge hupper)]
    positivity

theorem iwaniecGOdd_le_of_even_geometricBound
    (n : Nat) {C s : Real} (hC : 0 ≤ C) (hs : 1 ≤ s)
    (hbound : ∀ u : Real, 2 ≤ u →
      iwaniecGEven n u ≤ C * u * Real.exp (-u)) :
    iwaniecGOdd n s ≤
      Real.exp 1 / 3 * C * s * Real.exp (-s) := by
  by_cases hthree : s ≤ 3
  · rw [iwaniecGOdd_of_le_three n hthree]
    have hthreeBound := iwaniecGOdd_integral_le_of_even_bound
      n hC (s := (3 : Real)) (by norm_num) hbound
    have hshape := three_le_mul_exp_three_sub hs hthree
    have htargetShape : Real.exp (1 - (3 : Real)) ≤
        Real.exp 1 / 3 * s * Real.exp (-s) := by
      let scale := Real.exp (-2) / 3
      have hscale : 0 ≤ scale := by dsimp [scale]; positivity
      have hscaled := mul_le_mul_of_nonneg_left hshape hscale
      have hprodLeft : scale * 3 = Real.exp (1 - (3 : Real)) := by
        dsimp [scale]
        ring
      have hprodOne : Real.exp (-2) * Real.exp (3 - s) =
          Real.exp (1 - s) := by
        rw [← Real.exp_add]
        congr 1 <;> ring
      have hprodTwo : Real.exp 1 * Real.exp (-s) =
          Real.exp (1 - s) := by
        rw [← Real.exp_add]
        congr 1 <;> ring
      calc
        Real.exp (1 - (3 : Real)) = scale * 3 := hprodLeft.symm
        _ ≤ scale * (s * Real.exp (3 - s)) := hscaled
        _ = Real.exp 1 / 3 * s * Real.exp (-s) := by
          calc
            scale * (s * Real.exp (3 - s)) =
                s / 3 * (Real.exp (-2) * Real.exp (3 - s)) := by
              dsimp [scale]
              ring
            _ = s / 3 * Real.exp (1 - s) := by rw [hprodOne]
            _ = s / 3 * (Real.exp 1 * Real.exp (-s)) := by rw [hprodTwo]
            _ = _ := by ring
    have hscaled := mul_le_mul_of_nonneg_left htargetShape hC
    calc
      iwaniecGOdd n 3 ≤ C * Real.exp (1 - (3 : Real)) := hthreeBound
      _ ≤ C * (Real.exp 1 / 3 * s * Real.exp (-s)) := hscaled
      _ = _ := by ring
  · have hfirst := iwaniecGOdd_integral_le_of_even_bound n hC
      (le_of_not_ge hthree) hbound
    have hsThree : 3 ≤ s := le_of_not_ge hthree
    have hcoeff : Real.exp 1 ≤ Real.exp 1 / 3 * s := by
      have he : 0 < Real.exp 1 := Real.exp_pos _
      nlinarith
    have hexpOne : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    have hshape : Real.exp (1 - s) ≤
        Real.exp 1 / 3 * s * Real.exp (-s) := by
      rw [hexpOne]
      exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.exp_pos _))
    have hscaled := mul_le_mul_of_nonneg_left hshape hC
    calc
      iwaniecGOdd n s ≤ C * Real.exp (1 - s) := hfirst
      _ ≤ C * (Real.exp 1 / 3 * s * Real.exp (-s)) := hscaled
      _ = _ := by ring

theorem iwaniecGEven_succ_integral_le_of_odd_bound
    (n : Nat) {D s : Real} (hD : 0 ≤ D) (hs : 2 ≤ s)
    (hbound : ∀ u : Real, 1 ≤ u →
      iwaniecGOdd n u ≤ D * u * Real.exp (-u)) :
    iwaniecGEven (n + 1) s ≤ D * Real.exp (1 - s) := by
  by_cases hupper : s ≤ 6 + 2 * (n : Real)
  · let upper : Real := 6 + 2 * n
    let actual := fun t : Real => iwaniecGOdd n (t - 1) / (t - 1)
    let majorant := fun t : Real => D * Real.exp (1 - t)
    have hactualCont : ContinuousOn actual (Set.Icc s upper) := by
      have hodd := (iwaniecGEven_GOdd_continuousOn n).2
      have hshift : ContinuousOn (fun t : Real => iwaniecGOdd n (t - 1))
          (Set.Icc s upper) := by
        have hsub : ContinuousOn (fun t : Real => t - 1)
            (Set.Icc s upper) := by fun_prop
        apply hodd.comp hsub
        intro t ht
        change t - 1 ∈ Set.Icc (1 : Real) (5 + 2 * n)
        constructor
        · linarith [ht.1]
        · dsimp [upper] at ht ⊢
          linarith [ht.2]
      dsimp [actual]
      have hsub : ContinuousOn (fun t : Real => t - 1)
          (Set.Icc s upper) := by fun_prop
      apply hshift.div hsub
      intro t ht
      change t - 1 ≠ 0
      linarith [ht.1]
    have hmajorantCont : ContinuousOn majorant (Set.Icc s upper) := by
      dsimp [majorant]
      fun_prop
    have hmono :
        (∫ t in s..upper, actual t) ≤ ∫ t in s..upper, majorant t := by
      have hactualInt : IntervalIntegrable actual volume s upper := by
        have hc : ContinuousOn actual (Set.uIcc s upper) := by
          rw [Set.uIcc_of_le hupper]
          exact hactualCont
        exact hc.intervalIntegrable
      have hmajorantInt : IntervalIntegrable majorant volume s upper := by
        have hc : ContinuousOn majorant (Set.uIcc s upper) := by
          rw [Set.uIcc_of_le hupper]
          exact hmajorantCont
        exact hc.intervalIntegrable
      apply intervalIntegral.integral_mono_on hupper hactualInt hmajorantInt
      intro t ht
      have htPos : 0 < t - 1 := by linarith [ht.1]
      have hpoint := hbound (t - 1) (by linarith [ht.1])
      dsimp [actual, majorant]
      apply (div_le_iff₀ htPos).2
      have hexpEq : Real.exp (-(t - 1)) = Real.exp (1 - t) := by ring_nf
      rw [hexpEq] at hpoint
      nlinarith
    calc
      iwaniecGEven (n + 1) s = ∫ t in s..upper, actual t := by
        simpa [upper, actual] using iwaniecGEven_succ n hupper
      _ ≤ ∫ t in s..upper, majorant t := hmono
      _ = D * (∫ t in s..upper, Real.exp (1 - t)) := by
        dsimp [majorant]
        rw [intervalIntegral.integral_const_mul]
      _ ≤ D * Real.exp (1 - s) := by
        gcongr
        exact intervalIntegral_exp_one_sub_le hupper
  · rw [iwaniecGEven_succ_eq_zero n (le_of_not_ge hupper)]
    positivity

theorem iwaniecGEven_succ_high_geometricBound
    (n : Nat) {C s : Real} (hC : 0 ≤ C) (hs : 4 ≤ s)
    (hbound : ∀ u : Real, 1 ≤ u →
      iwaniecGOdd n u ≤ Real.exp 1 / 3 * C * u * Real.exp (-u)) :
    iwaniecGEven (n + 1) s ≤
      C * iwaniecContractionA * s * Real.exp (-s) := by
  let D := Real.exp 1 / 3 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfirst := iwaniecGEven_succ_integral_le_of_odd_bound
    n hD (s := s) (by linarith) (by simpa [D] using hbound)
  have hexpOne : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have hnumeric : Real.exp 1 ^ 2 / 3 ≤ iwaniecContractionA * s := by
    have hA := (exp_one_sq_div_twelve_lt_iwaniecContractionA).le
    calc
      Real.exp 1 ^ 2 / 3 = 4 * (Real.exp 1 ^ 2 / 12) := by ring
      _ ≤ 4 * iwaniecContractionA :=
        mul_le_mul_of_nonneg_left hA (by norm_num)
      _ ≤ iwaniecContractionA * s := by
        nlinarith [mul_le_mul_of_nonneg_left hs iwaniecContractionA_nonneg]
  have hshape : D * Real.exp (1 - s) ≤
      C * iwaniecContractionA * s * Real.exp (-s) := by
    dsimp [D]
    rw [hexpOne]
    have hscaled := mul_le_mul_of_nonneg_right hnumeric
      (mul_nonneg hC (le_of_lt (Real.exp_pos (-s))))
    calc
      Real.exp 1 / 3 * C * (Real.exp 1 * Real.exp (-s)) =
          (C * Real.exp (-s)) * (Real.exp 1 ^ 2 / 3) := by ring
      _ ≤ (C * Real.exp (-s)) * (iwaniecContractionA * s) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hscaled
      _ = C * iwaniecContractionA * s * Real.exp (-s) := by ring
  exact hfirst.trans hshape

theorem iwaniecGEven_succ_low_geometricBound
    (n : Nat) {C s : Real} (hC : 0 ≤ C)
    (hlower : 2 ≤ s) (hupper : s ≤ 4)
    (hbound : ∀ u : Real, 1 ≤ u →
      iwaniecGOdd n u ≤ Real.exp 1 / 3 * C * u * Real.exp (-u)) :
    iwaniecGEven (n + 1) s ≤
      C * iwaniecContractionA * s * Real.exp (-s) := by
  let D := Real.exp 1 / 3 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfour := iwaniecGEven_succ_integral_le_of_odd_bound
    n hD (s := (4 : Real)) (by norm_num) (by simpa [D] using hbound)
  have hthree := hbound (3 : Real) (by norm_num)
  have hratio : 1 ≤ (3 : Real) / (s - 1) := by
    have hden : 0 < s - 1 := by linarith
    rw [le_div_iff₀ hden]
    linarith
  have hlogNonneg : 0 ≤ Real.log (3 / (s - 1)) := Real.log_nonneg hratio
  have hthreeScaled := mul_le_mul_of_nonneg_right hthree hlogNonneg
  have hdecomp := iwaniecGEven_succ_decompose_at_four n hlower hupper
  have hcoarse : iwaniecGEven (n + 1) s ≤
      D * Real.exp (-3) *
        (1 + 3 * Real.log (3 / (s - 1))) := by
    rw [show (1 : Real) - 4 = -3 by norm_num] at hfour
    calc
      iwaniecGEven (n + 1) s =
          iwaniecGEven (n + 1) 4 +
            iwaniecGOdd n 3 * Real.log (3 / (s - 1)) := hdecomp
      _ ≤ D * Real.exp (-3) +
          (Real.exp 1 / 3 * C * 3 * Real.exp (-3)) *
            Real.log (3 / (s - 1)) :=
        add_le_add hfour hthreeScaled
      _ = D * Real.exp (-3) *
          (1 + 3 * Real.log (3 / (s - 1))) := by
        dsimp [D]
        ring
  have hpsi := iwaniecPsi_le_two hlower hupper
  have hpsiScaled := mul_le_mul_of_nonneg_left hpsi
    (by positivity : 0 ≤ Real.exp 1 / 3)
  have hpsiA : Real.exp 1 / 3 * iwaniecPsi s ≤ iwaniecContractionA := by
    simpa [iwaniecContractionA] using hpsiScaled
  have hscale : 0 ≤ C * s * Real.exp (-s) := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hpsiA hscale
  have hsNe : s ≠ 0 := by linarith
  have hexp : Real.exp (s - 3) * Real.exp (-s) = Real.exp (-3) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  have hidentity : D * Real.exp (-3) *
        (1 + 3 * Real.log (3 / (s - 1))) =
      (Real.exp 1 / 3 * iwaniecPsi s) *
        (C * s * Real.exp (-s)) := by
    dsimp [D, iwaniecPsi]
    field_simp [hsNe]
    rw [mul_assoc C, hexp]
  calc
    iwaniecGEven (n + 1) s ≤ D * Real.exp (-3) *
        (1 + 3 * Real.log (3 / (s - 1))) := hcoarse
    _ = (Real.exp 1 / 3 * iwaniecPsi s) *
        (C * s * Real.exp (-s)) := hidentity
    _ ≤ iwaniecContractionA * (C * s * Real.exp (-s)) := hscaled
    _ = _ := by ring

theorem iwaniecGEven_succ_geometricBound
    (n : Nat) {C s : Real} (hC : 0 ≤ C) (hs : 2 ≤ s)
    (hbound : ∀ u : Real, 1 ≤ u →
      iwaniecGOdd n u ≤ Real.exp 1 / 3 * C * u * Real.exp (-u)) :
    iwaniecGEven (n + 1) s ≤
      C * iwaniecContractionA * s * Real.exp (-s) := by
  by_cases hupper : s ≤ 4
  · exact iwaniecGEven_succ_low_geometricBound n hC hs hupper hbound
  · exact iwaniecGEven_succ_high_geometricBound n hC
      (le_of_not_ge hupper) hbound

/-- Iwaniec 1971, Lemma 4, equations (3.4)--(3.5). -/
theorem iwaniecGEven_GOdd_geometricBound (n : Nat) :
    (∀ s : Real, 2 ≤ s →
      iwaniecGEven n s ≤
        iwaniecBaseA * iwaniecContractionA ^ n * s * Real.exp (-s)) ∧
    (∀ s : Real, 1 ≤ s →
      iwaniecGOdd n s ≤
        Real.exp 1 / 3 * iwaniecBaseA *
          iwaniecContractionA ^ n * s * Real.exp (-s)) := by
  induction n with
  | zero =>
      have heven : ∀ s : Real, 2 ≤ s →
          iwaniecGEven 0 s ≤
            iwaniecBaseA * iwaniecContractionA ^ 0 * s * Real.exp (-s) := by
        intro s hs
        rw [iwaniecGEven_zero]
        simpa using iwaniecGTwo_le_baseA_mul hs
      have hodd : ∀ s : Real, 1 ≤ s →
          iwaniecGOdd 0 s ≤ Real.exp 1 / 3 * iwaniecBaseA *
            iwaniecContractionA ^ 0 * s * Real.exp (-s) := by
        intro s hs
        have hraw := iwaniecGOdd_le_of_even_geometricBound
          0 iwaniecBaseA_nonneg hs (fun u hu => by simpa using heven u hu)
        simpa [mul_assoc] using hraw
      exact ⟨heven, hodd⟩
  | succ n ih =>
      let C := iwaniecBaseA * iwaniecContractionA ^ n
      have hC : 0 ≤ C := mul_nonneg iwaniecBaseA_nonneg
        (pow_nonneg iwaniecContractionA_nonneg _)
      have heven : ∀ s : Real, 2 ≤ s →
          iwaniecGEven (n + 1) s ≤
            iwaniecBaseA * iwaniecContractionA ^ (n + 1) *
              s * Real.exp (-s) := by
        intro s hs
        have hraw := iwaniecGEven_succ_geometricBound n hC hs
          (fun u hu => by simpa [C, mul_assoc] using ih.2 u hu)
        simpa [C, pow_succ, mul_assoc] using hraw
      have CnextNonneg :
          0 ≤ iwaniecBaseA * iwaniecContractionA ^ (n + 1) :=
        mul_nonneg iwaniecBaseA_nonneg
          (pow_nonneg iwaniecContractionA_nonneg _)
      exact ⟨heven, by
        intro s hs
        have hraw := iwaniecGOdd_le_of_even_geometricBound
          (n + 1) CnextNonneg hs heven
        simpa [mul_assoc] using hraw⟩

theorem iwaniecGEven_geometricBound
    (n : Nat) {s : Real} (hs : 2 ≤ s) :
    iwaniecGEven n s ≤
      iwaniecBaseA * iwaniecContractionA ^ n * s * Real.exp (-s) :=
  (iwaniecGEven_GOdd_geometricBound n).1 s hs

theorem iwaniecGOdd_geometricBound
    (n : Nat) {s : Real} (hs : 1 ≤ s) :
    iwaniecGOdd n s ≤
      Real.exp 1 / 3 * iwaniecBaseA *
        iwaniecContractionA ^ n * s * Real.exp (-s) :=
  (iwaniecGEven_GOdd_geometricBound n).2 s hs

theorem summable_iwaniecGEven {s : Real} (hs : 2 ≤ s) :
    Summable (fun n : Nat => iwaniecGEven n s) := by
  let fixedValue := iwaniecBaseA * s * Real.exp (-s)
  have hgeom := summable_geometric_of_lt_one
    iwaniecContractionA_nonneg iwaniecContractionA_lt_one
  have hmajor : Summable (fun n : Nat => fixedValue * iwaniecContractionA ^ n) :=
    hgeom.mul_left fixedValue
  apply hmajor.of_nonneg_of_le
  · intro n
    exact iwaniecGEven_nonneg n hs
  · intro n
    dsimp [fixedValue]
    have h := iwaniecGEven_geometricBound n hs
    nlinarith

theorem summable_iwaniecGOdd {s : Real} (hs : 1 ≤ s) :
    Summable (fun n : Nat => iwaniecGOdd n s) := by
  let fixedValue := Real.exp 1 / 3 * iwaniecBaseA * s * Real.exp (-s)
  have hgeom := summable_geometric_of_lt_one
    iwaniecContractionA_nonneg iwaniecContractionA_lt_one
  have hmajor : Summable (fun n : Nat => fixedValue * iwaniecContractionA ^ n) :=
    hgeom.mul_left fixedValue
  apply hmajor.of_nonneg_of_le
  · intro n
    exact iwaniecGOdd_nonneg n hs
  · intro n
    dsimp [fixedValue]
    have h := iwaniecGOdd_geometricBound n hs
    nlinarith

theorem iwaniecEvenSieveSeries_nonneg
    {s : Real} (hs : 2 ≤ s) :
    0 ≤ iwaniecEvenSieveSeries s := by
  unfold iwaniecEvenSieveSeries
  exact tsum_nonneg fun n => iwaniecGEven_nonneg n hs

theorem iwaniecOddSieveSeries_nonneg
    {s : Real} (hs : 1 ≤ s) :
    0 ≤ iwaniecOddSieveSeries s := by
  unfold iwaniecOddSieveSeries
  exact tsum_nonneg fun n => iwaniecGOdd_nonneg n hs

theorem iwaniecEvenSieveSeries_le_geometric
    {s : Real} (hs : 2 ≤ s) :
    iwaniecEvenSieveSeries s ≤
      (iwaniecBaseA * s * Real.exp (-s)) *
        (1 - iwaniecContractionA)⁻¹ := by
  let fixedValue := iwaniecBaseA * s * Real.exp (-s)
  have hgeom := hasSum_geometric_of_lt_one
    iwaniecContractionA_nonneg iwaniecContractionA_lt_one
  have hmajor := hgeom.mul_left fixedValue
  have hle := (summable_iwaniecGEven hs).tsum_le_tsum
    (fun n => by
      have h := iwaniecGEven_geometricBound n hs
      dsimp [fixedValue]
      nlinarith)
    hmajor.summable
  unfold iwaniecEvenSieveSeries
  calc
    (∑' n : Nat, iwaniecGEven n s) ≤
        ∑' n : Nat, fixedValue * iwaniecContractionA ^ n := hle
    _ = fixedValue * (1 - iwaniecContractionA)⁻¹ := hmajor.tsum_eq
    _ = _ := rfl

theorem iwaniecOddSieveSeries_le_geometric
    {s : Real} (hs : 1 ≤ s) :
    iwaniecOddSieveSeries s ≤
      (Real.exp 1 / 3 * iwaniecBaseA * s * Real.exp (-s)) *
        (1 - iwaniecContractionA)⁻¹ := by
  let fixedValue := Real.exp 1 / 3 * iwaniecBaseA * s * Real.exp (-s)
  have hgeom := hasSum_geometric_of_lt_one
    iwaniecContractionA_nonneg iwaniecContractionA_lt_one
  have hmajor := hgeom.mul_left fixedValue
  have hle := (summable_iwaniecGOdd hs).tsum_le_tsum
    (fun n => by
      have h := iwaniecGOdd_geometricBound n hs
      dsimp [fixedValue]
      nlinarith)
    hmajor.summable
  unfold iwaniecOddSieveSeries
  calc
    (∑' n : Nat, iwaniecGOdd n s) ≤
        ∑' n : Nat, fixedValue * iwaniecContractionA ^ n := hle
    _ = fixedValue * (1 - iwaniecContractionA)⁻¹ := hmajor.tsum_eq
    _ = _ := rfl

theorem iwaniecEvenSievePartialSum_tendsto
    {s : Real} (hs : 2 ≤ s) :
    Filter.Tendsto (fun m => iwaniecEvenSievePartialSum m s)
      Filter.atTop (nhds (iwaniecEvenSieveSeries s)) := by
  exact (summable_iwaniecGEven hs).hasSum.tendsto_sum_nat

theorem iwaniecOddSievePartialSum_tendsto
    {s : Real} (hs : 1 ≤ s) :
    Filter.Tendsto (fun m => iwaniecOddSievePartialSum m s)
      Filter.atTop (nhds (iwaniecOddSieveSeries s)) := by
  exact (summable_iwaniecGOdd hs).hasSum.tendsto_sum_nat

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveSeriesEquations -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


/-!
# Iwaniec 1971, Section 3: passage from the recursive terms to the full series

The definitions of `iwaniecGEven` and `iwaniecGOdd` use finite upper limits,
because every individual term has compact support.  Equations (3.6)--(3.7)
are written with an upper limit of infinity.  This file proves that transport
term by term and then justifies the exchange of the infinite sum and integral.
-/

def iwaniecOddKernel (n : Nat) (t : Real) : Real :=
  iwaniecGOdd n (t - 1) / (t - 1)

def iwaniecEvenKernel (n : Nat) (t : Real) : Real :=
  iwaniecGEven n (t - 1) / (t - 1)

private theorem iwaniecOddKernel_Ioi_data
    (n : Nat) {s : Real} (hs : 2 ≤ s) :
    IntegrableOn (iwaniecOddKernel n) (Set.Ioi s) ∧
      ((∫ t in Set.Ioi s, iwaniecOddKernel n t) =
        iwaniecGEven (n + 1) s) := by
  let upper : Real := 6 + 2 * n
  by_cases hupper : s ≤ upper
  · have hcontinuous :
        ContinuousOn (iwaniecOddKernel n) (Set.Icc s upper) := by
      have hodd := (iwaniecGEven_GOdd_continuousOn n).2
      have hshift : ContinuousOn (fun t : Real => iwaniecGOdd n (t - 1))
          (Set.Icc s upper) := by
        have hsub : ContinuousOn (fun t : Real => t - 1)
            (Set.Icc s upper) := by fun_prop
        apply hodd.comp hsub
        intro t ht
        change t - 1 ∈ Set.Icc (1 : Real) (5 + 2 * n)
        constructor
        · linarith [ht.1]
        · dsimp [upper] at ht ⊢
          linarith [ht.2]
      change ContinuousOn
        (fun t : Real => iwaniecGOdd n (t - 1) / (t - 1))
        (Set.Icc s upper)
      have hsub : ContinuousOn (fun t : Real => t - 1)
          (Set.Icc s upper) := by fun_prop
      apply hshift.div hsub
      intro t ht
      change t - 1 ≠ 0
      linarith [ht.1]
    have hinterval : IntervalIntegrable (iwaniecOddKernel n) volume s upper := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hupper] using hcontinuous
    have htailZero : ∀ t ∈ Set.Ioi upper, iwaniecOddKernel n t = 0 := by
      intro t ht
      have hboundary : (5 : Real) + 2 * n ≤ t - 1 := by
        have ht' : upper < t := ht
        dsimp [upper] at ht'
        linarith
      simp [iwaniecOddKernel, iwaniecGOdd_eq_zero_of_boundary n hboundary]
    have htailIntegrable :
        IntegrableOn (iwaniecOddKernel n) (Set.Ioi upper) := by
      exact IntegrableOn.congr_fun integrableOn_zero
        (fun t ht => (htailZero t ht).symm) measurableSet_Ioi
    have hwhole : IntegrableOn (iwaniecOddKernel n) (Set.Ioi s) := by
      have hleft :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hupper).1 hinterval
      have hunion := hleft.union htailIntegrable
      simpa [Set.Ioc_union_Ioi_eq_Ioi hupper] using hunion
    refine And.intro hwhole ?_
    have hadd := intervalIntegral.integral_interval_add_Ioi'
      hinterval htailIntegrable
    have htailIntegral :
        (∫ t in Set.Ioi upper, iwaniecOddKernel n t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero htailZero
    rw [htailIntegral, add_zero] at hadd
    calc
      (∫ t in Set.Ioi s, iwaniecOddKernel n t) =
          ∫ t in Set.Ioc s upper, iwaniecOddKernel n t := by
        simpa [intervalIntegral.integral_of_le hupper] using hadd.symm
      _ = (∫ t in s..upper, iwaniecOddKernel n t) := by
        rw [intervalIntegral.integral_of_le hupper]
      _ = iwaniecGEven (n + 1) s := by
        simpa [upper, iwaniecOddKernel] using (iwaniecGEven_succ n hupper).symm
  · have hsUpper : upper ≤ s := le_of_not_ge hupper
    have hzero : ∀ t ∈ Set.Ioi s, iwaniecOddKernel n t = 0 := by
      intro t ht
      have hboundary : (5 : Real) + 2 * n ≤ t - 1 := by
        have ht' : s < t := ht
        dsimp [upper] at hsUpper
        linarith [ht']
      simp [iwaniecOddKernel, iwaniecGOdd_eq_zero_of_boundary n hboundary]
    have hintegrable : IntegrableOn (iwaniecOddKernel n) (Set.Ioi s) :=
      IntegrableOn.congr_fun integrableOn_zero
        (fun t ht => (hzero t ht).symm) measurableSet_Ioi
    refine And.intro hintegrable ?_
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
    exact (iwaniecGEven_succ_eq_zero n hsUpper).symm

private theorem iwaniecEvenKernel_Ioi_data
    (n : Nat) {s : Real} (hs : 3 ≤ s) :
    IntegrableOn (iwaniecEvenKernel n) (Set.Ioi s) ∧
      ((∫ t in Set.Ioi s, iwaniecEvenKernel n t) =
        iwaniecGOdd n s) := by
  let upper : Real := 5 + 2 * n
  by_cases hupper : s ≤ upper
  · have hcontinuous :
        ContinuousOn (iwaniecEvenKernel n) (Set.Icc s upper) := by
      have heven := (iwaniecGEven_GOdd_continuousOn n).1
      have hshift : ContinuousOn (fun t : Real => iwaniecGEven n (t - 1))
          (Set.Icc s upper) := by
        have hsub : ContinuousOn (fun t : Real => t - 1)
            (Set.Icc s upper) := by fun_prop
        apply heven.comp hsub
        intro t ht
        change t - 1 ∈ Set.Icc (2 : Real) (4 + 2 * n)
        constructor
        · linarith [ht.1]
        · dsimp [upper] at ht ⊢
          linarith [ht.2]
      change ContinuousOn
        (fun t : Real => iwaniecGEven n (t - 1) / (t - 1))
        (Set.Icc s upper)
      have hsub : ContinuousOn (fun t : Real => t - 1)
          (Set.Icc s upper) := by fun_prop
      apply hshift.div hsub
      intro t ht
      change t - 1 ≠ 0
      linarith [ht.1]
    have hinterval : IntervalIntegrable (iwaniecEvenKernel n) volume s upper := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hupper] using hcontinuous
    have htailZero : ∀ t ∈ Set.Ioi upper, iwaniecEvenKernel n t = 0 := by
      intro t ht
      have hboundary : (4 : Real) + 2 * n ≤ t - 1 := by
        have ht' : upper < t := ht
        dsimp [upper] at ht'
        linarith
      simp [iwaniecEvenKernel, iwaniecGEven_eq_zero_of_boundary n hboundary]
    have htailIntegrable :
        IntegrableOn (iwaniecEvenKernel n) (Set.Ioi upper) := by
      exact IntegrableOn.congr_fun integrableOn_zero
        (fun t ht => (htailZero t ht).symm) measurableSet_Ioi
    have hwhole : IntegrableOn (iwaniecEvenKernel n) (Set.Ioi s) := by
      have hleft :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hupper).1 hinterval
      have hunion := hleft.union htailIntegrable
      simpa [Set.Ioc_union_Ioi_eq_Ioi hupper] using hunion
    refine And.intro hwhole ?_
    have hadd := intervalIntegral.integral_interval_add_Ioi'
      hinterval htailIntegrable
    have htailIntegral :
        (∫ t in Set.Ioi upper, iwaniecEvenKernel n t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero htailZero
    rw [htailIntegral, add_zero] at hadd
    calc
      (∫ t in Set.Ioi s, iwaniecEvenKernel n t) =
          ∫ t in Set.Ioc s upper, iwaniecEvenKernel n t := by
        simpa [intervalIntegral.integral_of_le hupper] using hadd.symm
      _ = (∫ t in s..upper, iwaniecEvenKernel n t) := by
        rw [intervalIntegral.integral_of_le hupper]
      _ = iwaniecGOdd n s := by
        simpa [upper, iwaniecEvenKernel] using
          (iwaniecGOdd_of_three_le n hs hupper).symm
  · have hsUpper : upper ≤ s := le_of_not_ge hupper
    have hzero : ∀ t ∈ Set.Ioi s, iwaniecEvenKernel n t = 0 := by
      intro t ht
      have hboundary : (4 : Real) + 2 * n ≤ t - 1 := by
        have ht' : s < t := ht
        dsimp [upper] at hsUpper
        linarith [ht']
      simp [iwaniecEvenKernel, iwaniecGEven_eq_zero_of_boundary n hboundary]
    have hintegrable : IntegrableOn (iwaniecEvenKernel n) (Set.Ioi s) :=
      IntegrableOn.congr_fun integrableOn_zero
        (fun t ht => (hzero t ht).symm) measurableSet_Ioi
    refine And.intro hintegrable ?_
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
    exact (iwaniecGOdd_eq_zero n hsUpper).symm

theorem iwaniecGEven_succ_eq_integral_Ioi
    (n : Nat) {s : Real} (hs : 2 ≤ s) :
    iwaniecGEven (n + 1) s =
      ∫ t in Set.Ioi s, iwaniecOddKernel n t :=
  (iwaniecOddKernel_Ioi_data n hs).2.symm

theorem iwaniecOddKernel_integrableOn_Ioi
    (n : Nat) {s : Real} (hs : 2 ≤ s) :
    IntegrableOn (iwaniecOddKernel n) (Set.Ioi s) :=
  (iwaniecOddKernel_Ioi_data n hs).1

theorem iwaniecGOdd_eq_integral_Ioi
    (n : Nat) {s : Real} (hs : 3 ≤ s) :
    iwaniecGOdd n s =
      ∫ t in Set.Ioi s, iwaniecEvenKernel n t :=
  (iwaniecEvenKernel_Ioi_data n hs).2.symm

theorem iwaniecEvenKernel_integrableOn_Ioi
    (n : Nat) {s : Real} (hs : 3 ≤ s) :
    IntegrableOn (iwaniecEvenKernel n) (Set.Ioi s) :=
  (iwaniecEvenKernel_Ioi_data n hs).1

private theorem iwaniecOddKernel_nonneg
    (n : Nat) {s t : Real} (hs : 2 ≤ s) (ht : t ∈ Set.Ioi s) :
    0 ≤ iwaniecOddKernel n t := by
  have ht' : s < t := ht
  have hden : 0 < t - 1 := by linarith
  exact div_nonneg (iwaniecGOdd_nonneg n (by linarith [ht'])) hden.le

private theorem iwaniecEvenKernel_nonneg
    (n : Nat) {s t : Real} (hs : 3 ≤ s) (ht : t ∈ Set.Ioi s) :
    0 ≤ iwaniecEvenKernel n t := by
  have ht' : s < t := ht
  have hden : 0 < t - 1 := by linarith
  exact div_nonneg (iwaniecGEven_nonneg n (by linarith [ht'])) hden.le

/-- The odd recursive kernels may be summed under the improper integral. -/
theorem iwaniec_tsum_integral_oddKernel
    {s : Real} (hs : 2 ≤ s) :
    (∑' n : Nat, ∫ t in Set.Ioi s, iwaniecOddKernel n t) =
      ∫ t in Set.Ioi s, ∑' n : Nat, iwaniecOddKernel n t := by
  have hterm : ∀ n : Nat,
      Integrable (iwaniecOddKernel n) (volume.restrict (Set.Ioi s)) :=
    fun n => (iwaniecOddKernel_Ioi_data n hs).1
  have hnorm (n : Nat) :
      (∫ t in Set.Ioi s, norm (iwaniecOddKernel n t)) =
        iwaniecGEven (n + 1) s := by
    calc
      (∫ t in Set.Ioi s, norm (iwaniecOddKernel n t)) =
          ∫ t in Set.Ioi s, iwaniecOddKernel n t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact Real.norm_of_nonneg (iwaniecOddKernel_nonneg n hs ht)
      _ = iwaniecGEven (n + 1) s :=
        (iwaniecOddKernel_Ioi_data n hs).2
  have hshift : Summable (fun n : Nat => iwaniecGEven (n + 1) s) :=
    (summable_nat_add_iff 1).2 (summable_iwaniecGEven hs)
  have hnormSum : Summable (fun n : Nat =>
      ∫ t in Set.Ioi s, norm (iwaniecOddKernel n t)) := by
    simpa only [hnorm] using hshift
  exact integral_tsum_of_summable_integral_norm hterm hnormSum

/-- The even recursive kernels may be summed under the improper integral. -/
theorem iwaniec_tsum_integral_evenKernel
    {s : Real} (hs : 3 ≤ s) :
    (∑' n : Nat, ∫ t in Set.Ioi s, iwaniecEvenKernel n t) =
      ∫ t in Set.Ioi s, ∑' n : Nat, iwaniecEvenKernel n t := by
  have hterm : ∀ n : Nat,
      Integrable (iwaniecEvenKernel n) (volume.restrict (Set.Ioi s)) :=
    fun n => (iwaniecEvenKernel_Ioi_data n hs).1
  have hnorm (n : Nat) :
      (∫ t in Set.Ioi s, norm (iwaniecEvenKernel n t)) =
        iwaniecGOdd n s := by
    calc
      (∫ t in Set.Ioi s, norm (iwaniecEvenKernel n t)) =
          ∫ t in Set.Ioi s, iwaniecEvenKernel n t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact Real.norm_of_nonneg (iwaniecEvenKernel_nonneg n hs ht)
      _ = iwaniecGOdd n s := (iwaniecEvenKernel_Ioi_data n hs).2
  have hnormSum : Summable (fun n : Nat =>
      ∫ t in Set.Ioi s, norm (iwaniecEvenKernel n t)) := by
    simpa only [hnorm] using (summable_iwaniecGOdd (by linarith : 1 ≤ s))
  exact integral_tsum_of_summable_integral_norm hterm hnormSum

/-- Iwaniec 1971, equation (3.6). -/
theorem iwaniecEvenSieveSeries_eq_integral_Ioi_add_gTwo
    {s : Real} (hs : 2 ≤ s) :
    iwaniecEvenSieveSeries s =
      (∫ t in Set.Ioi s, iwaniecOddSieveSeries (t - 1) / (t - 1)) +
        iwaniecGTwo s := by
  have htail :
      (∑' n : Nat, iwaniecGEven (n + 1) s) =
        ∫ t in Set.Ioi s, iwaniecOddSieveSeries (t - 1) / (t - 1) := by
    calc
      (∑' n : Nat, iwaniecGEven (n + 1) s) =
          ∑' n : Nat, ∫ t in Set.Ioi s, iwaniecOddKernel n t := by
        apply tsum_congr
        intro n
        exact iwaniecGEven_succ_eq_integral_Ioi n hs
      _ = (∫ t in Set.Ioi s, ∑' n : Nat, iwaniecOddKernel n t) :=
        iwaniec_tsum_integral_oddKernel hs
      _ = (∫ t in Set.Ioi s,
          iwaniecOddSieveSeries (t - 1) / (t - 1)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _ht
        simp only [iwaniecOddKernel, iwaniecOddSieveSeries, tsum_div_const]
  unfold iwaniecEvenSieveSeries
  calc
    (∑' n : Nat, iwaniecGEven n s) =
        (∑ n ∈ Finset.range 1, iwaniecGEven n s) +
          ∑' n : Nat, iwaniecGEven (n + 1) s :=
      ((summable_iwaniecGEven hs).sum_add_tsum_nat_add 1).symm
    _ = iwaniecGTwo s + ∑' n : Nat, iwaniecGEven (n + 1) s := by
      simp [iwaniecGEven_zero]
    _ = iwaniecGTwo s +
        (∫ t in Set.Ioi s,
          iwaniecOddSieveSeries (t - 1) / (t - 1)) := by rw [htail]
    _ = _ := add_comm _ _

/-- Iwaniec 1971, the first branch of equation (3.7). -/
theorem iwaniecOddSieveSeries_eq_integral_Ioi
    {s : Real} (hs : 3 ≤ s) :
    iwaniecOddSieveSeries s =
      ∫ t in Set.Ioi s, iwaniecEvenSieveSeries (t - 1) / (t - 1) := by
  unfold iwaniecOddSieveSeries
  calc
    (∑' n : Nat, iwaniecGOdd n s) =
        ∑' n : Nat, ∫ t in Set.Ioi s, iwaniecEvenKernel n t := by
      apply tsum_congr
      intro n
      exact iwaniecGOdd_eq_integral_Ioi n hs
    _ = (∫ t in Set.Ioi s, ∑' n : Nat, iwaniecEvenKernel n t) :=
      iwaniec_tsum_integral_evenKernel hs
    _ = (∫ t in Set.Ioi s,
        iwaniecEvenSieveSeries (t - 1) / (t - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _ht
      simp only [iwaniecEvenKernel, iwaniecEvenSieveSeries, tsum_div_const]

/-- Iwaniec 1971, the fixedValue branch of equation (3.7). -/
theorem iwaniecOddSieveSeries_eq_three
    {s : Real} (_hs : 1 ≤ s) (hthree : s ≤ 3) :
    iwaniecOddSieveSeries s = iwaniecOddSieveSeries 3 := by
  unfold iwaniecOddSieveSeries
  apply tsum_congr
  intro n
  exact iwaniecGOdd_of_le_three n hthree

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveSeriesLocalFormula -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


/-!
# Iwaniec 1971, equation (3.9)

This is the local part of Lemma 5.  It uses only equations (3.6)--(3.7):
on the interval `2 <= s <= 4`, the odd series in the kernel is fixedValue at its
value at `3`.  No value for that fixedValue is assumed here.
-/

theorem iwaniecGEven_succ_sub_eq_intervalIntegral_oddKernel
    (n : Nat) {a b : Real} (ha : 2 ≤ a) (hab : a ≤ b) :
    iwaniecGEven (n + 1) a - iwaniecGEven (n + 1) b =
      ∫ t in a..b, iwaniecOddKernel n t := by
  have hdiff := integral_Ioi_sub_Ioi
    (iwaniecOddKernel_integrableOn_Ioi n ha) hab
  rw [← iwaniecGEven_succ_eq_integral_Ioi n ha,
    ← iwaniecGEven_succ_eq_integral_Ioi n (ha.trans hab)] at hdiff
  exact hdiff

private theorem iwaniecOddKernel_nonneg_on_interval
    (n : Nat) {a b t : Real} (ha : 2 ≤ a) (ht : t ∈ Set.Ioc a b) :
    0 ≤ iwaniecOddKernel n t := by
  have ht' : a < t := ht.1
  have hden : 0 < t - 1 := by linarith
  exact div_nonneg (iwaniecGOdd_nonneg n (by linarith [ht'])) hden.le

/-- The odd kernels may also be summed under any finite interval integral in
their common domain. -/
theorem iwaniec_tsum_intervalIntegral_oddKernel
    {a b : Real} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑' n : Nat, ∫ t in a..b, iwaniecOddKernel n t) =
      ∫ t in a..b, ∑' n : Nat, iwaniecOddKernel n t := by
  have hb : 2 ≤ b := ha.trans hab
  have hterm : ∀ n : Nat,
      Integrable (iwaniecOddKernel n) (volume.restrict (Set.Ioc a b)) := by
    intro n
    exact (iwaniecOddKernel_integrableOn_Ioi n ha).mono_set
      Set.Ioc_subset_Ioi_self
  have hnorm (n : Nat) :
      (∫ t in Set.Ioc a b, ‖iwaniecOddKernel n t‖) =
        iwaniecGEven (n + 1) a - iwaniecGEven (n + 1) b := by
    calc
      (∫ t in Set.Ioc a b, ‖iwaniecOddKernel n t‖) =
          ∫ t in Set.Ioc a b, iwaniecOddKernel n t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact Real.norm_of_nonneg
          (iwaniecOddKernel_nonneg_on_interval n ha ht)
      _ = (∫ t in a..b, iwaniecOddKernel n t) := by
        rw [intervalIntegral.integral_of_le hab]
      _ = iwaniecGEven (n + 1) a - iwaniecGEven (n + 1) b :=
        (iwaniecGEven_succ_sub_eq_intervalIntegral_oddKernel n ha hab).symm
  have hsumA : Summable (fun n : Nat => iwaniecGEven (n + 1) a) :=
    (summable_nat_add_iff 1).2 (summable_iwaniecGEven ha)
  have hsumB : Summable (fun n : Nat => iwaniecGEven (n + 1) b) :=
    (summable_nat_add_iff 1).2 (summable_iwaniecGEven hb)
  have hnormSum : Summable (fun n : Nat =>
      ∫ t in Set.Ioc a b, ‖iwaniecOddKernel n t‖) := by
    simpa only [hnorm] using hsumA.sub hsumB
  have hswap := integral_tsum_of_summable_integral_norm hterm hnormSum
  simpa only [intervalIntegral.integral_of_le hab] using hswap

theorem iwaniecEvenSieveSeries_eq_gTwo_add_tail
    {s : Real} (hs : 2 ≤ s) :
    iwaniecEvenSieveSeries s =
      iwaniecGTwo s + ∑' n : Nat, iwaniecGEven (n + 1) s := by
  unfold iwaniecEvenSieveSeries
  calc
    (∑' n : Nat, iwaniecGEven n s) =
        (∑ n ∈ Finset.range 1, iwaniecGEven n s) +
          ∑' n : Nat, iwaniecGEven (n + 1) s :=
      ((summable_iwaniecGEven hs).sum_add_tsum_nat_add 1).symm
    _ = _ := by simp [iwaniecGEven_zero]

theorem intervalIntegral_inv_sub_one
    {s : Real} (hs : 1 < s) :
    (∫ t in s..(4 : Real), (t - 1)⁻¹) =
      Real.log (3 / (s - 1)) := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun x : Real => x⁻¹) 1]
  convert (integral_inv_of_pos (a := s - 1) (b := (3 : Real))
    (by linarith) (by norm_num)) using 1 <;>
    ring

theorem intervalIntegral_oddSeriesKernel_eq_at_three_mul_log
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    (∫ t in s..(4 : Real),
        iwaniecOddSieveSeries (t - 1) / (t - 1)) =
      iwaniecOddSieveSeries 3 * Real.log (3 / (s - 1)) := by
  have hpoint :
      (∫ t in s..(4 : Real),
          iwaniecOddSieveSeries (t - 1) / (t - 1)) =
        ∫ t in s..(4 : Real), iwaniecOddSieveSeries 3 / (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htIcc : t ∈ Set.Icc s (4 : Real) := by
      simpa [Set.uIcc_of_le hupper] using ht
    have htLower : 1 ≤ t - 1 := by linarith [htIcc.1]
    have htUpper : t - 1 ≤ 3 := by linarith [htIcc.2]
    change iwaniecOddSieveSeries (t - 1) / (t - 1) =
      iwaniecOddSieveSeries 3 / (t - 1)
    rw [iwaniecOddSieveSeries_eq_three htLower htUpper]
  rw [hpoint]
  calc
    (∫ t in s..(4 : Real), iwaniecOddSieveSeries 3 / (t - 1)) =
        iwaniecOddSieveSeries 3 *
          (∫ t in s..(4 : Real), (t - 1)⁻¹) := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    _ = _ := by rw [intervalIntegral_inv_sub_one (by linarith)]

theorem iwaniecEvenSieveTail_sub_at_four
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    (∑' n : Nat, iwaniecGEven (n + 1) s) -
        (∑' n : Nat, iwaniecGEven (n + 1) 4) =
      iwaniecOddSieveSeries 3 * Real.log (3 / (s - 1)) := by
  have hsumS : Summable (fun n : Nat => iwaniecGEven (n + 1) s) :=
    (summable_nat_add_iff 1).2 (summable_iwaniecGEven hlower)
  have hsumFour : Summable (fun n : Nat => iwaniecGEven (n + 1) 4) :=
    (summable_nat_add_iff 1).2 (summable_iwaniecGEven (by norm_num))
  calc
    (∑' n : Nat, iwaniecGEven (n + 1) s) -
        (∑' n : Nat, iwaniecGEven (n + 1) 4) =
        ∑' n : Nat,
          (iwaniecGEven (n + 1) s - iwaniecGEven (n + 1) 4) := by
      rw [hsumS.tsum_sub hsumFour]
    _ = ∑' n : Nat, ∫ t in s..(4 : Real), iwaniecOddKernel n t := by
      apply tsum_congr
      intro n
      exact iwaniecGEven_succ_sub_eq_intervalIntegral_oddKernel n hlower hupper
    _ = (∫ t in s..(4 : Real), ∑' n : Nat, iwaniecOddKernel n t) :=
      iwaniec_tsum_intervalIntegral_oddKernel hlower hupper
    _ = (∫ t in s..(4 : Real),
        iwaniecOddSieveSeries (t - 1) / (t - 1)) := by
      apply intervalIntegral.integral_congr
      intro t _ht
      simp only [iwaniecOddKernel, iwaniecOddSieveSeries, tsum_div_const]
    _ = _ := intervalIntegral_oddSeriesKernel_eq_at_three_mul_log hlower hupper

/-- Iwaniec 1971, equation (3.9), before evaluating the global fixedValue
`F(3)`. -/
theorem iwaniecEvenSieveSeries_local_formula
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecEvenSieveSeries s =
      iwaniecEvenSieveSeries 4 +
        (iwaniecOddSieveSeries 3 + 3) * Real.log (3 / (s - 1)) +
        s - 4 := by
  have hsplitS := iwaniecEvenSieveSeries_eq_gTwo_add_tail hlower
  have hsplitFour := iwaniecEvenSieveSeries_eq_gTwo_add_tail (by norm_num : (2 : Real) ≤ 4)
  have htail := iwaniecEvenSieveTail_sub_at_four hlower hupper
  have hgS := iwaniecGTwo_eq hlower hupper
  have hgFour := iwaniecGTwo_eq_zero_of_four_le (le_refl (4 : Real))
  rw [hgS] at hsplitS
  rw [hgFour, zero_add] at hsplitFour
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.Analytic.MertensReciprocal -/
section
/- Adapted for Lean 4.35 from Jayyhk/erdos-lean, Apache-2.0,
   32434b3a0859bb1e485fa7e530f38eee73a3debf, problems/696/Erdos696.lean.
   Mertens portion used by Alex Chengyu Li's proof of Erdos 1212,
   crabsatellite/erdos-1212-visible-lattice-path at
   400001f0847afe36a26c588d34445210dbdc116e. -/

namespace Erdos696.Mertens
open scoped BigOperators Topology
open Nat Real Finset Filter MeasureTheory ArithmeticFunction
noncomputable section

/-! ### Step 1: Von Mangoldt sum identity

Using ∑_{d|n} Λ(d) = log n, we get:
∑_{n=1}^{N} Λ(n) · ⌊N/n⌋ = ∑_{n=1}^{N} log n = log(N!)
-/

/-
∑_{n=1}^{N} log n = log(N!).
-/
lemma sum_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) = Real.log (N ! : ℝ) := by
  erw [ Finset.sum_Ico_eq_sum_range ];
  rw [ ← Real.log_prod ] <;> norm_cast <;> norm_num [ add_comm, Finset.prod_range_succ' ]

/-
∑_{n=1}^{N} Λ(n) · ⌊N/n⌋ = log(N!).
This follows from ∑_{d|n} Λ(d) = log n by swapping the order of summation.
-/
lemma sum_vonMangoldt_floor (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (N / n : ℕ) = Real.log (N ! : ℝ) := by
  -- By interchanging the order of summation, we get:
  have h_interchange : ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, (Λ d : ℝ)) = ∑ d ∈ Finset.Icc 1 N, (Λ d : ℝ) * (N / d : ℕ) := by
    -- By Fubini's theorem, we can interchange the order of summation.
    have h_fubini : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (Λ d : ℝ) = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then (Λ d : ℝ) else 0) := by
      rw [ Finset.sum_comm, Finset.sum_congr rfl ];
      simp +contextual [ Finset.sum_ite, Nat.mem_divisors ];
      intro x hx₁ hx₂; rw [ ← Finset.sum_subset ( show x.divisors ⊆ Finset.filter ( fun d => d ∣ x ) ( Finset.Icc 1 N ) from fun y hy => Finset.mem_filter.mpr ⟨ Finset.mem_Icc.mpr ⟨ Nat.pos_of_mem_divisors hy, Nat.le_trans ( Nat.divisor_le hy ) hx₂ ⟩, Nat.dvd_of_mem_divisors hy ⟩ ) ] ; aesop;
    simp_all +decide [ Finset.sum_ite ];
    refine' Finset.sum_congr rfl fun x hx => _;
    rw [ mul_comm, show Finset.filter ( fun y => x ∣ y ) ( Finset.Icc 1 N ) = Finset.image ( fun y => x * y ) ( Finset.Icc 1 ( N / x ) ) from ?_, Finset.card_image_of_injective _ fun y z h => mul_left_cancel₀ ( by linarith [ Finset.mem_Icc.mp hx ] ) h ] ; aesop;
    ext y; simp [Finset.mem_image];
    exact ⟨ fun h => ⟨ y / x, ⟨ Nat.div_pos ( Nat.le_of_dvd h.1.1 h.2 ) ( Finset.mem_Icc.mp hx |>.1 ), Nat.div_le_div_right h.1.2 ⟩, Nat.mul_div_cancel' h.2 ⟩, by rintro ⟨ a, ⟨ ha₁, ha₂ ⟩, rfl ⟩ ; exact ⟨ ⟨ by nlinarith [ Finset.mem_Icc.mp hx |>.1 ], by nlinarith [ Finset.mem_Icc.mp hx |>.2, Nat.div_mul_le_self N x ] ⟩, by simp +decide ⟩ ⟩;
  simp_all +decide [ ArithmeticFunction.vonMangoldt_sum ];
  exact h_interchange ▸ sum_log_eq_log_factorial N

/-! ### Step 2: Stirling-type bound for log(N!)

We need log(N!) = N log N - N + O(log N).
-/

/-
log(N!) ≤ N · log N. This is a weak upper bound.
-/
lemma log_factorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N ! : ℝ) ≤ N * Real.log N := by
  rw [ ← Real.log_pow ] ; gcongr ; norm_cast ; induction hN <;> simp_all +decide [ Nat.factorial_succ, pow_succ' ];
  exact le_trans ‹_› ( by gcongr ; linarith )

/-
log(N!) ≥ N · log N - N. This follows from Stirling or direct estimation.
-/
lemma log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    N * Real.log N - N ≤ Real.log (N ! : ℝ) := by
  induction hN <;> simp_all +decide [ Nat.factorial_succ ];
  rw [ Real.log_mul ( by positivity ) ( by positivity ), add_mul ];
  have := Real.log_le_sub_one_of_pos ( by positivity : 0 < ( ( Nat.cast:ℕ →ℝ ) ‹_› + 1 ) / ( Nat.cast:ℕ →ℝ ) ‹_› );
  rw [ Real.log_div ] at this <;> first | positivity | ring_nf at * ; nlinarith [ mul_inv_cancel₀ ( by positivity : ( ( Nat.cast:ℕ →ℝ ) ‹_› ) ≠ 0 ) ] ;

/-! ### Step 3: ∑ Λ(n)/n = log N + O(1) -/

/-
∑_{n=1}^{N} Λ(n)/n is bounded between log N - C and log N + C.
-/
lemma vonMangoldt_reciprocal_bounded :
    ∃ C : ℝ, ∀ N : ℕ, N ≥ 2 →
      |∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n - Real.log N| ≤ C := by
  use Real.log 4 + 5;
  intro N hN
  have h_sum : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (N / n : ℕ) = Real.log (N ! : ℝ) := by
    convert sum_vonMangoldt_floor N using 1;
  -- Write ⌊N/n⌋ = N/n - frac(N/n) where 0 ≤ frac < 1. Then:
  have h_frac : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (N / n : ℕ) = N * ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n - ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (Int.fract (N / n : ℝ)) := by
    rw [ Finset.mul_sum _ _ _ ];
    rw [ ← Finset.sum_sub_distrib ] ; refine' Finset.sum_congr rfl fun x hx => _ ; rw [ Int.fract ] ; ring;
    rw [ show ⌊ ( N : ℝ ) * ( x : ℝ ) ⁻¹⌋ = N / x from Int.floor_eq_iff.mpr ⟨ by rw [ ← div_eq_mul_inv ] ; rw [ le_div_iff₀ ( Nat.cast_pos.mpr <| Finset.mem_Icc.mp hx |>.1 ) ] ; norm_cast; linarith [ Nat.div_mul_le_self N x ], by rw [ ← div_eq_mul_inv ] ; rw [ div_lt_iff₀ ( Nat.cast_pos.mpr <| Finset.mem_Icc.mp hx |>.1 ) ] ; norm_cast; linarith [ Nat.div_add_mod N x, Nat.mod_lt N ( Finset.mem_Icc.mp hx |>.1 ) ] ⟩ ];
    norm_cast;
  -- Now: 0 ≤ ∑ Λ(n) · frac(N/n) ≤ ∑ Λ(n) = ψ(N) ≤ (log 4 + 4) · N (by Chebyshev.psi_le_const_mul_self)
  have h_frac_bound : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (Int.fract (N / n : ℝ)) ≤ (Real.log 4 + 4) * N := by
    have h_frac_bound : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) ≤ (Real.log 4 + 4) * N := by
      convert Chebyshev.psi_le_const_mul_self ( show 0 ≤ ( N : ℝ ) by positivity ) using 1;
      refine' Finset.sum_bij ( fun x hx => x ) _ _ _ _ <;> aesop;
    exact le_trans ( Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ( by exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg ) ( Int.fract_lt_one _ |> le_of_lt ) ) h_frac_bound;
  -- Now: log(N!) is between N·log(N) - N and N·log(N) (by log_factorial_ge and log_factorial_le)
  have h_log_factorial : N * Real.log N - N ≤ Real.log (N ! : ℝ) ∧ Real.log (N ! : ℝ) ≤ N * Real.log N := by
    exact ⟨ log_factorial_ge N ( by linarith ), log_factorial_le N ( by linarith ) ⟩;
  rw [ abs_le ];
  constructor <;> nlinarith [ show ( N : ℝ ) ≥ 2 by norm_cast, show ( ∑ n ∈ Finset.Icc 1 N, Λ n * Int.fract ( N / n : ℝ ) ) ≥ 0 by exact Finset.sum_nonneg fun _ _ => mul_nonneg ( by exact_mod_cast vonMangoldt_nonneg ) ( Int.fract_nonneg _ ) ]

/-! ### Step 4: ∑_{p≤N} log(p)/p = log N + O(1)

Subtracting the prime power contributions. -/

/-
The prime power contribution ∑_{p^k, k≥2} log(p)/p^k converges.
-/
lemma prime_power_reciprocal_bounded :
    ∃ C : ℝ, ∀ N : ℕ,
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 2 (Nat.log p N),
          Real.log p / (p : ℝ) ^ k ≤ C := by
  -- We bound the inner sum using the formula $\sum_{k=2}^{\infty} \frac{\log p}{p^k} = \frac{\log p}{p^2} \frac{1}{1 - 1/p} = \frac{\log p}{p(p-1)}$.
  have h_inner_bound : ∀ p : ℕ, p.Prime → ∑' k : ℕ, Real.log p / (p ^ (k + 2) : ℝ) ≤ Real.log p / (p * (p - 1) : ℝ) := by
    intro p hp
    have h_inner_sum : ∑' k : ℕ, (Real.log p) / (p ^ (k + 2) : ℝ) = (Real.log p) / (p ^ 2 : ℝ) * (1 / (1 - 1 / (p : ℝ))) := by
      ring_nf;
      rw [ tsum_mul_left, tsum_geometric_of_lt_one ( by positivity ) ( inv_lt_one_of_one_lt₀ ( mod_cast hp.one_lt ) ) ];
    convert h_inner_sum.le using 1 ; ring;
    grind;
  -- We sum the inner bounds over all primes $p$.
  have h_sum_inner_bound : Summable (fun p : ℕ => if p.Prime then Real.log p / (p * (p - 1) : ℝ) else 0) := by
    -- We compare our sum to a convergent p-series.
    have h_compare : ∀ p : ℕ, p ≥ 2 → (if p.Prime then Real.log p / (p * (p - 1) : ℝ) else 0) ≤ 2 * (Real.log p / p ^ 2 : ℝ) := by
      intro p hp; split_ifs <;> ring_nf <;> norm_num;
      · field_simp;
        rw [ div_le_iff₀ ] <;> nlinarith [ show ( p : ℝ ) ≥ 2 by norm_cast, Real.log_nonneg ( show ( p : ℝ ) ≥ 1 by norm_cast; linarith ) ];
      · positivity;
    -- We know that $\sum_{p} \frac{\log p}{p^2}$ converges.
    have h_sum_log_p : Summable (fun p : ℕ => Real.log p / p ^ 2 : ℕ → ℝ) := by
      -- We can compare our series with the convergent p-series $\sum_{n=1}^{\infty} \frac{1}{n^{3/2}}$.
      have h_compare : ∀ n : ℕ, n ≥ 2 → (Real.log n / n ^ 2 : ℝ) ≤ 1 / n ^ (3 / 2 : ℝ) := by
        intro n hn
        have : Real.log n ≤ Real.sqrt n := by
          have := Real.log_le_sub_one_of_pos ( by positivity : 0 < Real.sqrt n / 2 );
          rw [ Real.log_div ( by positivity ) ( by positivity ), Real.log_sqrt ( by positivity ) ] at this;
          have := Real.log_two_lt_d9 ; norm_num at * ; linarith;
        rw [ div_le_div_iff₀ ] <;> try positivity;
        exact le_trans ( mul_le_mul_of_nonneg_right this <| by positivity ) <| by rw [ Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add <| by positivity ] ; norm_num;
      exact Summable.of_nonneg_of_le ( fun n => by positivity ) ( fun n => if hn : n < 2 then by interval_cases n <;> norm_num else h_compare n ( le_of_not_gt hn ) ) ( Real.summable_one_div_nat_rpow.2 ( by norm_num ) );
    rw [ ← summable_nat_add_iff 2 ] at *;
    exact Summable.of_nonneg_of_le ( fun n => by split_ifs <;> first | positivity | exact div_nonneg ( Real.log_nonneg <| by norm_cast; linarith ) <| mul_nonneg ( Nat.cast_nonneg _ ) <| sub_nonneg.mpr <| Nat.one_le_cast.mpr <| by linarith ) ( fun n => h_compare _ <| by linarith ) <| h_sum_log_p.mul_left 2;
  -- We use the bound on the inner sum to bound the outer sum.
  have h_outer_bound : ∀ N : ℕ, ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), ∑ k ∈ Finset.Icc 2 (Nat.log p N), Real.log p / (p ^ k : ℝ) ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), Real.log p / (p * (p - 1) : ℝ) := by
    intro N
    apply Finset.sum_le_sum
    intro p hp
    have h_inner_bound_p : ∑ k ∈ Finset.Icc 2 (Nat.log p N), Real.log p / (p ^ k : ℝ) ≤ ∑' k : ℕ, Real.log p / (p ^ (k + 2) : ℝ) := by
      erw [ Finset.sum_Ico_eq_sum_range ];
      simpa only [ add_comm ] using! Summable.sum_le_tsum ( Finset.range ( Nat.log p N + 1 - 2 ) ) ( fun _ _ => by positivity ) ( by exact Summable.mul_left _ <| by simpa using! summable_geometric_of_lt_one ( by positivity ) ( inv_lt_one_of_one_lt₀ <| Nat.one_lt_cast.mpr <| Nat.Prime.one_lt <| by aesop ) |> Summable.comp_injective <| by intro a; aesop );
    exact le_trans h_inner_bound_p <| h_inner_bound p <| Finset.mem_filter.mp hp |>.2;
  exact ⟨ _, fun N => le_trans ( h_outer_bound N ) ( by simpa [ Finset.sum_filter ] using Summable.sum_le_tsum ( Finset.range ( N + 1 ) ) ( fun _ _ => by split_ifs <;> first | positivity | exact div_nonneg ( Real.log_nonneg <| Nat.one_le_cast.2 <| Nat.Prime.pos <| by assumption ) <| mul_nonneg ( Nat.cast_nonneg _ ) <| sub_nonneg.2 <| Nat.one_le_cast.2 <| Nat.Prime.pos <| by assumption ) h_sum_inner_bound ) ⟩

/-
∑_{p≤N} log(p)/p = log N + O(1).
-/
lemma prime_log_reciprocal_bounded :
    ∃ C : ℝ, ∀ N : ℕ, N ≥ 2 →
      |∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        Real.log p / (p : ℝ) - Real.log N| ≤ C := by
  -- By definition of von Mangoldt function, we have $\sum_{n=1}^{N} \Lambda(n)/n = \sum_{p \leq N, p \text{ prime}} \sum_{k=1}^{\log_p(N)} \frac{\log(p)}{p^k}$.
  have h_vonMangoldt_sum : ∀ N : ℕ, N ≥ 2 → (∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n) = (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (∑ k ∈ Finset.Icc 1 (Nat.log p N), (Real.log p) / (p : ℝ) ^ k)) := by
    intro N hN;
    have h_sum_prime_powers : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), ∑ k ∈ Finset.Icc 1 (Nat.log p N), (vonMangoldt (p^k) : ℝ) / p^k := by
      have h_sum_prime_powers : Finset.filter (fun n => vonMangoldt n ≠ 0) (Finset.Icc 1 N) = Finset.biUnion (Finset.filter Nat.Prime (Finset.range (N + 1))) (fun p => Finset.image (fun k => p^k) (Finset.Icc 1 (Nat.log p N))) := by
        ext n
        simp [vonMangoldt];
        constructor <;> intro hn
        all_goals generalize_proofs at *;
        · obtain ⟨ p, k, hp, hk, rfl ⟩ := hn.2.1;
          exact ⟨ p, ⟨ by linarith [ Nat.le_self_pow hk.ne' p ], hp.nat_prime ⟩, k, ⟨ hk, Nat.le_log_of_pow_le hp.nat_prime.one_lt hn.1.2 ⟩, rfl ⟩;
        · rcases hn with ⟨ p, ⟨ hp₁, hp₂ ⟩, k, ⟨ hk₁, hk₂ ⟩, rfl ⟩ ; refine' ⟨ ⟨ Nat.one_le_pow _ _ hp₂.pos, Nat.pow_le_of_le_log ( by linarith [ hp₂.pos ] ) hk₂ ⟩, _, _, _, _ ⟩ <;> norm_cast <;> simp_all +decide [ Nat.Prime.ne_zero, Nat.Prime.ne_one ] ;
          · exact hp₂.isPrimePow.pow ( by linarith );
          · exact Nat.ne_of_gt ( Nat.minFac_pos _ );
          · lia
      generalize_proofs at *; (
      have h_sum_prime_powers : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n = ∑ n ∈ Finset.filter (fun n => vonMangoldt n ≠ 0) (Finset.Icc 1 N), (vonMangoldt n : ℝ) / n := by
        rw [ Finset.sum_filter_of_ne ] ; aesop
      generalize_proofs at *; (
      rw [ h_sum_prime_powers, ‹ { n ∈ Icc 1 N | Λ n ≠ 0 } = _ ›, Finset.sum_biUnion ];
      · exact Finset.sum_congr rfl fun p hp => by rw [ Finset.sum_image <| by intros a ha b hb hab; exact Nat.pow_right_injective ( Nat.Prime.one_lt <| Finset.mem_filter.mp hp |>.2 ) hab ] ; norm_cast;
      · intros p hp q hq hpq; simp_all +decide [ Finset.disjoint_left ] ;
        intro a x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃; subst_vars; have := Nat.Prime.dvd_of_dvd_pow hp.2 ( hy₃.symm ▸ dvd_pow_self _ ( by linarith ) ) ; simp_all +decide [ Nat.prime_dvd_prime_iff_eq ] ;))
    generalize_proofs at *; (
    convert h_sum_prime_powers using 3;
    rw [ ArithmeticFunction.vonMangoldt_apply ];
    rw [ if_pos ];
    · rw [ Nat.Prime.pow_minFac ] ; aesop;
      linarith [ Finset.mem_Icc.mp ‹_› ];
    · exact Nat.Prime.isPrimePow ( Finset.mem_filter.mp ‹_› |>.2 ) |> fun h => h.pow ( by linarith [ Finset.mem_Icc.mp ‹_› ] ));
  obtain ⟨ C₁, hC₁ ⟩ := vonMangoldt_reciprocal_bounded
  obtain ⟨ C₂, hC₂ ⟩ := prime_power_reciprocal_bounded
  use C₁ + C₂
  intro N hN
  have h_sum_eq : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (∑ k ∈ Finset.Icc 1 (Nat.log p N), (Real.log p) / (p : ℝ) ^ k)) = (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (Real.log p) / (p : ℝ)) + (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (∑ k ∈ Finset.Icc 2 (Nat.log p N), (Real.log p) / (p : ℝ) ^ k)) := by
    rw [ ← Finset.sum_add_distrib, Finset.sum_congr rfl ];
    intro p hp; erw [ Finset.Icc_eq_cons_Ioc ( Nat.succ_le_of_lt ( Nat.log_pos ( Nat.Prime.one_lt ( Finset.mem_filter.mp hp |>.2 ) ) ( by linarith [ Finset.mem_range.mp ( Finset.mem_filter.mp hp |>.1 ) ] ) ) ), Finset.sum_cons ] ; aesop;
  have := hC₁ N hN; rw [ abs_le ] at *; constructor <;> linarith [ hC₂ N, h_vonMangoldt_sum N hN, show ( 0 : ℝ ) ≤ ∑ p ∈ Finset.filter Nat.Prime ( Finset.range ( N + 1 ) ), ∑ k ∈ Finset.Icc 2 ( Nat.log p N ), Real.log p / p ^ k from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg ( Real.log_nonneg <| mod_cast Nat.Prime.pos <| by aesop ) <| pow_nonneg ( Nat.cast_nonneg _ ) _ ] ;

/-! ### Step 5: Abel summation gives convergence of ∑ 1/p - log log N

The key idea: from the bounded estimate |∑ log(p)/p - log N| ≤ C,
Abel summation converts this into convergence of ∑ 1/p - log log N.

Abel summation: ∑_{p≤N} 1/p = S(N)/log N + ∫₂^N S(t)/(t·log²t) dt
where S(t) = ∑_{p≤t} log(p)/p = log t + O(1).

The integral ∫ (log t + O(1))/(t·log²t) dt = ∫ 1/(t·log t) dt + ∫ O(1)/(t·log²t) dt
= log log t + convergent integral.

So ∑ 1/p - log log N → some value M.
-/

/-
The prime reciprocal sum ∑_{p≤N} 1/p - log(log N) converges to some limit.
This follows from Abel summation applied to the bounded estimate
|∑ log(p)/p - log N| ≤ C.
-/
lemma prime_reciprocal_sum_convergence :
    ∃ M : ℝ, Tendsto
      (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        1 / (p : ℝ) - Real.log (Real.log N))
      atTop (𝓝 M) := by
  obtain ⟨ C, hC ⟩ := prime_log_reciprocal_bounded;
  -- Let $S(N) = \sum_{p \leq N} \frac{\log p}{p}$. Then $S(N) = \log N + e(N)$ where $|e(N)| \leq C$.
  set S : ℕ → ℝ := fun N => ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (Real.log p) / (p : ℝ)
  have hS : ∀ N : ℕ, N ≥ 2 → |S N - Real.log N| ≤ C := by
    assumption;
  -- By Abel's summation formula, we have $\sum_{p \leq N} \frac{1}{p} = \frac{S(N)}{\log N} + \int_{2}^{N} \frac{S(t)}{t \log^2 t} dt$.
  have h_abel : ∀ N : ℕ, N ≥ 2 → (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (1 : ℝ) / p) = S N / Real.log N + ∫ t in (2 : ℝ)..N, S (Nat.floor t) / (t * (Real.log t)^2) := by
    intro N hN
    have h_abel_step : ∀ n : ℕ, 2 ≤ n → (∑ p ∈ ((Finset.range (n + 1)).filter Nat.Prime), (1 : ℝ) / p) = S n / Real.log n + ∑ k ∈ Finset.Ico 2 n, S k * (1 / Real.log k - 1 / Real.log (k + 1)) := by
      intro n hn;
      induction hn <;> simp_all +decide [ Finset.sum_Ico_succ_top ];
      · norm_num [ Finset.sum_filter, Finset.sum_range_succ, S ];
        ring_nf; norm_num;
      · simp_all +decide [ Finset.sum_filter, Finset.sum_range_succ ];
        simp +zetaDelta at *;
        split_ifs <;> simp_all +decide [ Finset.sum_filter, Finset.sum_range_succ ];
        · field_simp;
          rw [ eq_comm, div_add', div_eq_iff ] <;> ring;
          · norm_num [ mul_assoc, mul_comm, mul_left_comm, ne_of_gt ( Real.log_pos ( show ( 1 + ( ‹ℕ› : ℝ ) ) > 1 by norm_cast; linarith ) ), ne_of_gt ( Real.log_pos ( show ( ‹ℕ› : ℝ ) > 1 by norm_cast ) ) ] ; ring;
          · exact ne_of_gt <| Real.log_pos <| by norm_cast; linarith;
          · exact ne_of_gt <| Real.log_pos <| by norm_cast; linarith;
        · ring;
    -- The integral of $S(t)/(t \log^2 t)$ over $[k, k+1]$ is equal to $S(k) \cdot (1/\log k - 1/\log(k+1))$.
    have h_integral_step : ∀ k : ℕ, 2 ≤ k → ∫ t in (k : ℝ)..((k + 1) : ℝ), S (Nat.floor t) / (t * (Real.log t)^2) = S k * (1 / Real.log k - 1 / Real.log (k + 1)) := by
      intro k hk; erw [ intervalIntegral.integral_of_le ( by norm_num ) ] ; erw [ MeasureTheory.integral_Ioc_eq_integral_Ioo ] ; erw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [ show ⌊x⌋₊ = k from Nat.floor_eq_iff ( by linarith [ hx.1 ] ) |>.2 ⟨ by linarith [ hx.1 ], by linarith [ hx.2 ] ⟩ ] ] ; norm_num;
      rw [ ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ] <;> norm_num;
      rw [ intervalIntegral.integral_eq_sub_of_hasDerivAt ];
      rotate_right;
      use fun x => -S k / Real.log x;
      · ring;
      · intro x hx; convert HasDerivAt.div ( hasDerivAt_const _ _ ) ( Real.hasDerivAt_log ( show x ≠ 0 from by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) ) ( ne_of_gt <| Real.log_pos <| show x > 1 from by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) using 1 ; ring;
      · apply_rules [ ContinuousOn.intervalIntegrable ];
        exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const ( ContinuousAt.mul continuousAt_id <| ContinuousAt.pow ( Real.continuousAt_log <| by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) _ ) <| ne_of_gt <| mul_pos ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) <| sq_pos_of_pos <| Real.log_pos <| by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ;
    induction hN <;> simp_all +decide [ Finset.sum_Ico_succ_top ];
    rename_i k hk ih; rw [ h_abel_step _ ( by linarith ) ] ; simp_all +decide [ Finset.sum_Ico_succ_top ] ;
    rw [ ← h_integral_step k hk, intervalIntegral.integral_add_adjacent_intervals ] <;> apply_rules [ MeasureTheory.IntegrableOn.intervalIntegrable ];
    · refine' MeasureTheory.Integrable.mono' _ _ _;
      refine' fun t => ( Real.log t + C ) / ( t * Real.log t ^ 2 );
      · exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div ( ContinuousAt.add ( Real.continuousAt_log ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) ) continuousAt_const ) ( ContinuousAt.mul continuousAt_id ( ContinuousAt.pow ( Real.continuousAt_log ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) ) 2 ) ) ( ne_of_gt ( mul_pos ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) ( sq_pos_of_pos ( Real.log_pos ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) ) ) ) ) );
      · refine' Measurable.aestronglyMeasurable _;
        fun_prop;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Icc ] with x hx;
        rw [ Real.norm_of_nonneg ( div_nonneg ( Finset.sum_nonneg fun _ _ => div_nonneg ( Real.log_nonneg ( Nat.one_le_cast.mpr ( Nat.Prime.pos ( by aesop ) ) ) ) ( Nat.cast_nonneg _ ) ) ( mul_nonneg ( by cases Set.mem_uIcc.mp hx <;> linarith ) ( sq_nonneg _ ) ) ) ];
        gcongr;
        · exact mul_nonneg ( by cases Set.mem_uIcc.mp hx <;> linarith ) ( sq_nonneg _ );
        · have := hS ⌊x⌋₊ ( Nat.le_floor <| by norm_num; cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) ; rw [ abs_le ] at this ; linarith [ Real.log_le_log ( Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) <| Nat.floor_le <| show 0 ≤ x by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ] ;
    · refine' MeasureTheory.Integrable.mono' _ _ _;
      refine' fun t => ( ∑ p ∈ Finset.range ( k + 2 ), Real.log p / p ) / ( t * Real.log t ^ 2 );
      · exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const ( ContinuousAt.mul continuousAt_id <| ContinuousAt.pow ( Real.continuousAt_log <| by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) _ ) <| ne_of_gt <| mul_pos ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] ) <| sq_pos_of_pos <| Real.log_pos <| by cases Set.mem_uIcc.mp hx <;> linarith [ show ( k : ℝ ) ≥ 2 by norm_cast ] );
      · refine' Measurable.aestronglyMeasurable _;
        fun_prop;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Icc ] with x hx;
        rw [ Real.norm_of_nonneg ( div_nonneg ( Finset.sum_nonneg fun _ _ => div_nonneg ( Real.log_nonneg ( Nat.one_le_cast.mpr ( Nat.Prime.pos ( by aesop ) ) ) ) ( Nat.cast_nonneg _ ) ) ( mul_nonneg ( by cases Set.mem_uIcc.mp hx <;> linarith ) ( sq_nonneg _ ) ) ) ];
        gcongr;
        · exact mul_nonneg ( by cases Set.mem_uIcc.mp hx <;> linarith ) ( sq_nonneg _ );
        · exact fun p hp => Finset.mem_range.mpr ( Nat.lt_succ_of_le ( Nat.le_trans ( Finset.mem_range_succ_iff.mp ( Finset.mem_filter.mp hp |>.1 ) ) ( Nat.floor_le_of_le ( by cases Set.mem_uIcc.mp hx <;> norm_num at * <;> linarith ) ) ) );
  -- We'll use the fact that $\int_{2}^{N} \frac{S(t)}{t \log^2 t} dt$ converges to a value as $N \to \infty$.
  have h_integral : ∃ M : ℝ, Filter.Tendsto (fun N : ℕ => ∫ t in (2 : ℝ)..N, S (Nat.floor t) / (t * (Real.log t)^2) - 1 / (t * Real.log t)) Filter.atTop (nhds M) := by
    -- We'll use the fact that $\int_{2}^{N} \frac{S(t) - \log t}{t \log^2 t} dt$ converges to a value as $N \to \infty$.
    have h_integral : ∃ M : ℝ, Filter.Tendsto (fun N : ℕ => ∫ t in (2 : ℝ)..N, (S (Nat.floor t) - Real.log t) / (t * (Real.log t)^2)) Filter.atTop (nhds M) := by
      -- We'll use the fact that $\int_{2}^{N} \frac{S(t) - \log t}{t \log^2 t} dt$ is absolutely convergent.
      have h_abs_conv : MeasureTheory.IntegrableOn (fun t : ℝ => |(S (Nat.floor t) - Real.log t) / (t * (Real.log t)^2)|) (Set.Ici 2) := by
        -- We'll use the fact that $|S(t) - \log t| \leq C$ for all $t \geq 2$.
        have h_bound : ∀ t : ℝ, 2 ≤ t → |(S (Nat.floor t) - Real.log t) / (t * (Real.log t)^2)| ≤ (C + 1) / (t * (Real.log t)^2) := by
          intros t ht
          have h_abs : |S (Nat.floor t) - Real.log t| ≤ C + 1 := by
            have := hS ⌊t⌋₊ ( Nat.le_floor <| mod_cast ht );
            rw [ abs_le ] at *;
            constructor <;> linarith [ show Real.log t ≤ Real.log ⌊t⌋₊ + 1 by rw [ Real.log_le_iff_le_exp ( by positivity ) ] ; rw [ Real.exp_add, Real.exp_log ( Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| by linarith ) ] ; nlinarith [ Nat.lt_floor_add_one t, Real.add_one_le_exp 1, Real.log_le_sub_one_of_pos <| show 0 < ( ⌊t⌋₊ : ℝ ) by exact Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| by linarith ], show Real.log ⌊t⌋₊ ≤ Real.log t by exact Real.log_le_log ( Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| by linarith ) <| Nat.floor_le <| by positivity ];
          rw [ abs_div, abs_of_nonneg ( by positivity : 0 ≤ t * Real.log t ^ 2 ) ] ; gcongr;
        -- We'll use the fact that $\int_{2}^{\infty} \frac{1}{t \log^2 t} dt$ converges.
        have h_integral_conv : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t)^2)) (Set.Ici 2) := by
          -- We can use the substitution $u = \log t$, then $du = \frac{1}{t} dt$.
          suffices h_subst : MeasureTheory.IntegrableOn (fun u : ℝ => 1 / u^2) (Set.Ici (Real.log 2)) by
            have h_subst : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t)^2)) (Set.Ici 2) := by
              have : MeasureTheory.IntegrableOn (fun u : ℝ => 1 / u^2) (Set.image Real.log (Set.Ici 2)) := by
                exact h_subst.mono_set <| Set.image_subset_iff.mpr fun x hx => Real.log_le_log ( by norm_num ) hx
              rw [ MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul ] at this;
              any_goals intro x hx; exact Real.hasDerivAt_log ( by linarith [ Set.mem_Ici.mp hx ] ) |> HasDerivAt.hasDerivWithinAt;
              · refine' this.congr_fun _ _;
                · intro x hx; simp +decide [ abs_of_nonneg ( inv_nonneg.mpr ( show 0 ≤ x by linarith [ Set.mem_Ici.mp hx ] ) ), mul_comm ] ;
                · norm_num;
              · norm_num;
              · exact fun x hx y hy hxy => Real.log_injOn_pos ( show 0 < x by linarith [ Set.mem_Ici.mp hx ] ) ( show 0 < y by linarith [ Set.mem_Ici.mp hy ] ) hxy;
            convert h_subst using 1;
          have h_integral_conv : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ici (Real.log 2)) := by
            rw [ integrableOn_Ici_iff_integrableOn_Ioi ] ; rw [ integrableOn_Ioi_rpow_iff ] <;> norm_num ; positivity;
          norm_cast at * ; aesop;
        refine' h_integral_conv.const_mul ( C + 1 ) |> fun h => h.mono' _ _;
        · refine' Measurable.aestronglyMeasurable _;
          fun_prop;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ici ] with t ht using by simpa [ div_eq_mul_inv ] using h_bound t ht;
      have h_abs_conv : MeasureTheory.IntegrableOn (fun t : ℝ => (S (Nat.floor t) - Real.log t) / (t * (Real.log t)^2)) (Set.Ici 2) := by
        refine' h_abs_conv.mono' _ _;
        · refine' Measurable.aestronglyMeasurable _;
          fun_prop;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ici ] with x hx using le_rfl;
      have h_abs_conv : Filter.Tendsto (fun N : ℕ => ∫ t in (2 : ℝ)..N, (S (Nat.floor t) - Real.log t) / (t * (Real.log t)^2)) Filter.atTop (nhds (∫ t in Set.Ici 2, (S (Nat.floor t) - Real.log t) / (t * (Real.log t)^2))) := by
        rw [ MeasureTheory.integral_Ici_eq_integral_Ioi ];
        apply_rules [ MeasureTheory.intervalIntegral_tendsto_integral_Ioi ];
        · exact h_abs_conv.mono_set <| Set.Ioi_subset_Ici_self;
        · exact tendsto_natCast_atTop_atTop;
      exact ⟨ _, h_abs_conv ⟩;
    convert h_integral using 4;
    grind +qlia;
  obtain ⟨ M, hM ⟩ := h_integral;
  have h_integral_split : ∀ N : ℕ, N ≥ 2 → ∫ t in (2 : ℝ)..N, S (Nat.floor t) / (t * (Real.log t)^2) - 1 / (t * Real.log t) = (∫ t in (2 : ℝ)..N, S (Nat.floor t) / (t * (Real.log t)^2)) - (Real.log (Real.log N) - Real.log (Real.log 2)) := by
    intro N hN; rw [ intervalIntegral.integral_sub ] <;> norm_num;
    · rw [ intervalIntegral.integral_eq_sub_of_hasDerivAt ];
      rotate_right;
      use fun x => Real.log ( Real.log x );
      · norm_cast;
      · intro x hx; convert HasDerivAt.log ( Real.hasDerivAt_log ( show x ≠ 0 by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) ( ne_of_gt <| Real.log_pos <| show x > 1 by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) using 1 ; ring;
      · apply_rules [ ContinuousOn.intervalIntegrable ];
        exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.mul ( ContinuousAt.inv₀ ( Real.continuousAt_log ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) ( ne_of_gt ( Real.log_pos ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) ) ) ( ContinuousAt.inv₀ ( continuousAt_id ) ( ne_of_gt ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) );
    · apply_rules [ MeasureTheory.IntegrableOn.intervalIntegrable ];
      refine' MeasureTheory.Integrable.mono' _ _ _;
      refine' fun t => ( C + Real.log N ) / ( t * Real.log t ^ 2 );
      · exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun t ht => ContinuousAt.div continuousAt_const ( ContinuousAt.mul continuousAt_id <| ContinuousAt.pow ( Real.continuousAt_log <| by cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) _ ) <| ne_of_gt <| mul_pos ( by cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) <| sq_pos_of_pos <| Real.log_pos <| by cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] );
      · refine' Measurable.aestronglyMeasurable _;
        fun_prop;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Icc ] with t ht;
        rw [ Real.norm_of_nonneg ( div_nonneg ( Finset.sum_nonneg fun _ _ => div_nonneg ( Real.log_nonneg ( Nat.one_le_cast.mpr ( Nat.Prime.pos ( by aesop ) ) ) ) ( Nat.cast_nonneg _ ) ) ( mul_nonneg ( by cases Set.mem_uIcc.mp ht <;> linarith ) ( sq_nonneg _ ) ) ) ];
        gcongr;
        · exact mul_nonneg ( by cases Set.mem_uIcc.mp ht <;> linarith ) ( sq_nonneg _ );
        · have := hS ⌊t⌋₊ ( Nat.le_floor <| by norm_num; cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] );
          linarith [ abs_le.mp this, Real.log_le_log ( Nat.cast_pos.mpr <| Nat.floor_pos.mpr <| by cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) <| Nat.floor_le ( by cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] : 0 ≤ t ) |> le_trans <| show ( t : ℝ ) ≤ N by cases Set.mem_uIcc.mp ht <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ];
    · apply_rules [ ContinuousOn.intervalIntegrable ];
      exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.mul ( ContinuousAt.inv₀ ( Real.continuousAt_log ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) ( ne_of_gt ( Real.log_pos ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) ) ) ( ContinuousAt.inv₀ ( continuousAt_id ) ( ne_of_gt ( by cases Set.mem_uIcc.mp hx <;> linarith [ show ( N : ℝ ) ≥ 2 by norm_cast ] ) ) );
  have h_limit : Filter.Tendsto (fun N : ℕ => S N / Real.log N + (Real.log (Real.log N) - Real.log (Real.log 2)) + (∫ t in (2 : ℝ)..N, S (Nat.floor t) / (t * (Real.log t)^2) - 1 / (t * Real.log t)) - Real.log (Real.log N)) Filter.atTop (nhds (1 + M - Real.log (Real.log 2))) := by
    have h_limit : Filter.Tendsto (fun N : ℕ => S N / Real.log N) Filter.atTop (nhds 1) := by
      have h_limit : Filter.Tendsto (fun N : ℕ => (S N - Real.log N) / Real.log N) Filter.atTop (nhds 0) := by
        refine' squeeze_zero_norm' _ _;
        use fun N => C / Real.log N;
        · filter_upwards [ Filter.eventually_ge_atTop 2 ] with N hN using by rw [ Real.norm_eq_abs, abs_div, abs_of_nonneg ( Real.log_nonneg ( Nat.one_le_cast.mpr ( by linarith ) ) ) ] ; exact div_le_div_of_nonneg_right ( hS N hN ) ( Real.log_nonneg ( Nat.one_le_cast.mpr ( by linarith ) ) ) ;
        · exact tendsto_const_nhds.div_atTop ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
      simpa using h_limit.add_const 1 |> Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with N hN using by rw [ sub_div, div_self <| ne_of_gt <| Real.log_pos <| Nat.one_lt_cast.mpr hN ] ; ring );
    convert Filter.Tendsto.add ( Filter.Tendsto.add h_limit hM ) tendsto_const_nhds using 2 ; ring;
  exact ⟨ _, Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_ge_atTop 2 ] with N hN; rw [ h_abel N hN, h_integral_split N hN ] ; ring ) h_limit ⟩

end
end Erdos696.Mertens
end
