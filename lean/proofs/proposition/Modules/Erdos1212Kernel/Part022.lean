import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part020
import Erdos1212Kernel.Part021
import Mathlib.Algebra.BigOperators.Fin

/- Erdos1212Kernel.IwaniecWeightedIntegralSandwich -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecWeightedLogKernelIntegral
    (b : Real → Real) (lower upper : Real) : Real :=
  ∫ x in lower..upper, b x * iwaniecLogKernel x

theorem sum_unitInterval_integrals
    (f : Real → Real) {B A : Nat} (hBA : B ≤ A)
    (hf : ContinuousOn f
      (Set.Icc (((B - 1 : Nat) : Real)) (A : Real))) :
    (∑ n ∈ Finset.Icc B A,
      ∫ x in ((n - 1 : Nat) : Real)..(n : Real), f x) =
        ∫ x in ((B - 1 : Nat) : Real)..(A : Real), f x := by
  induction A, hBA using Nat.le_induction with
  | base => simp
  | succ A hBA ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hleftCont : ContinuousOn f
          (Set.Icc (((B - 1 : Nat) : Real)) (A : Real)) := by
        apply hf.mono
        intro x hx
        exact ⟨hx.1, hx.2.trans (by norm_cast; omega)⟩
      rw [ih hleftCont]
      have hpred : A + 1 - 1 = A := by omega
      rw [hpred]
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · apply ContinuousOn.intervalIntegrable
        have hleftOrder : ((B - 1 : Nat) : Real) ≤ (A : Real) := by
          norm_cast
          omega
        rw [Set.uIcc_of_le hleftOrder]
        exact hleftCont
      · apply ContinuousOn.intervalIntegrable
        have hunitOrder : (A : Real) ≤ ((A + 1 : Nat) : Real) := by
          norm_cast
          omega
        rw [Set.uIcc_of_le hunitOrder]
        apply hf.mono
        intro x hx
        exact ⟨by
          have hpred : ((B - 1 : Nat) : Real) ≤ (A : Real) := by
            norm_cast
            omega
          exact hpred.trans hx.1, hx.2⟩

theorem iwaniecWeightedLogKernel_pastUnit_le_increment
    (b : Real → Real) {n : Nat} (hn : 3 ≤ n)
    (hbCont : ContinuousOn b
      (Set.Icc (((n - 1 : Nat) : Real)) (n : Real)))
    (hbMono : MonotoneOn b
      (Set.Icc (((n - 1 : Nat) : Real)) (n : Real))) :
    iwaniecWeightedLogKernelIntegral b ((n - 1 : Nat) : Real) (n : Real) ≤
      b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1)) := by
  rw [iwaniecLogLogIncrement_eq_intervalIntegral hn]
  unfold iwaniecWeightedLogKernelIntegral
  have horder : ((n - 1 : Nat) : Real) ≤ (n : Real) := by
    norm_cast
    omega
  have hkernelCont : ContinuousOn iwaniecLogKernel
      (Set.Icc (((n - 1 : Nat) : Real)) (n : Real)) := by
    apply iwaniecLogKernel_continuousOn_Ioi_one.mono
    intro x hx
    have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
      norm_cast
      omega
    exact lt_of_lt_of_le one_lt_two (hpred.trans hx.1)
  have hactualInt : IntervalIntegrable
      (fun x => b x * iwaniecLogKernel x) volume
      ((n - 1 : Nat) : Real) (n : Real) :=
    (by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le horder]
      simpa only [Pi.mul_apply] using! hbCont.mul hkernelCont)
  have hupperInt : IntervalIntegrable
      (fun x => b n * iwaniecLogKernel x) volume
      ((n - 1 : Nat) : Real) (n : Real) :=
    (by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le horder]
      simpa only [Pi.mul_apply] using!
        (continuousOn_const.mul hkernelCont :
          ContinuousOn ((fun _x : Real => b n) * iwaniecLogKernel)
            (Set.Icc (((n - 1 : Nat) : Real)) (n : Real))))
  have hmono :
      (∫ x in ((n - 1 : Nat) : Real)..(n : Real),
        b x * iwaniecLogKernel x) ≤
      ∫ x in ((n - 1 : Nat) : Real)..(n : Real),
        b n * iwaniecLogKernel x := by
    apply intervalIntegral.integral_mono_on horder hactualInt hupperInt
    intro x hx
    apply mul_le_mul_of_nonneg_right
    · apply hbMono hx
      exact ⟨horder, le_rfl⟩
      exact hx.2
    · exact (iwaniecLogKernel_pos
        (show (1 : Real) < x by
          have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
            norm_cast
            omega
          exact lt_of_lt_of_le one_lt_two (hpred.trans hx.1))).le
  simpa only [intervalIntegral.integral_const_mul] using hmono

theorem iwaniecWeightedLogKernel_nextIncrement_le_futureUnit
    (b : Real → Real) {n : Nat} (hn : 3 ≤ n)
    (hbCont : ContinuousOn b
      (Set.Icc (n : Real) ((n + 1 : Nat) : Real)))
    (hbMono : MonotoneOn b
      (Set.Icc (n : Real) ((n + 1 : Nat) : Real))) :
    b n * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) ≤
      iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) := by
  have hpred : n + 1 - 1 = n := by omega
  have hinc := iwaniecLogLogIncrement_eq_intervalIntegral
    (show 3 ≤ n + 1 by omega)
  rw [hpred] at hinc
  rw [hinc]
  unfold iwaniecWeightedLogKernelIntegral
  have horder : (n : Real) ≤ ((n + 1 : Nat) : Real) := by norm_cast; omega
  have hkernelCont : ContinuousOn iwaniecLogKernel
      (Set.Icc (n : Real) ((n + 1 : Nat) : Real)) := by
    apply iwaniecLogKernel_continuousOn_Ioi_one.mono
    intro x hx
    have hnReal : (3 : Real) ≤ n := by exact_mod_cast hn
    exact lt_of_lt_of_le (by norm_num : (1 : Real) < 3) (hnReal.trans hx.1)
  have hlowerInt : IntervalIntegrable
      (fun x => b n * iwaniecLogKernel x) volume
      (n : Real) ((n + 1 : Nat) : Real) :=
    (by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le horder]
      simpa only [Pi.mul_apply] using!
        (continuousOn_const.mul hkernelCont :
          ContinuousOn ((fun _x : Real => b n) * iwaniecLogKernel)
            (Set.Icc (n : Real) ((n + 1 : Nat) : Real))))
  have hactualInt : IntervalIntegrable
      (fun x => b x * iwaniecLogKernel x) volume
      (n : Real) ((n + 1 : Nat) : Real) :=
    (by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le horder]
      simpa only [Pi.mul_apply] using! hbCont.mul hkernelCont)
  have hmono :
      (∫ x in (n : Real)..((n + 1 : Nat) : Real),
        b n * iwaniecLogKernel x) ≤
      ∫ x in (n : Real)..((n + 1 : Nat) : Real),
        b x * iwaniecLogKernel x := by
    apply intervalIntegral.integral_mono_on horder hlowerInt hactualInt
    intro x hx
    apply mul_le_mul_of_nonneg_right
    · apply hbMono
      · exact ⟨le_rfl, horder⟩
      · exact hx
      · exact hx.1
    · exact (iwaniecLogKernel_pos
        (show (1 : Real) < x by
          have hnReal : (3 : Real) ≤ n := by exact_mod_cast hn
          exact lt_of_lt_of_le (by norm_num : (1 : Real) < 3)
            (hnReal.trans hx.1))).le
  simpa only [intervalIntegral.integral_const_mul] using hmono

theorem iwaniecWeightedIncrement_le_ratio_mul_futureUnit
    (b : Real → Real) {n : Nat} (hn : 3 ≤ n)
    (hbNonneg : 0 ≤ b n)
    (hbCont : ContinuousOn b
      (Set.Icc (n : Real) ((n + 1 : Nat) : Real)))
    (hbMono : MonotoneOn b
      (Set.Icc (n : Real) ((n + 1 : Nat) : Real))) :
    b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1)) ≤
      iwaniecLogKernelTwoStepRatio (n - 1) *
        iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) := by
  have hlocal := iwaniecLogLogIncrement_le_ratio_mul_next hn
  have hratioNonneg : 0 ≤ iwaniecLogKernelTwoStepRatio (n - 1) :=
    zero_le_one.trans (one_le_iwaniecLogKernelTwoStepRatio (by omega))
  calc
    b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1)) ≤
      b n * (iwaniecLogKernelTwoStepRatio (n - 1) *
        (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) :=
      mul_le_mul_of_nonneg_left hlocal hbNonneg
    _ = iwaniecLogKernelTwoStepRatio (n - 1) *
        (b n * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) := by
      ring
    _ ≤ iwaniecLogKernelTwoStepRatio (n - 1) *
        iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) := by
      exact mul_le_mul_of_nonneg_left
        (iwaniecWeightedLogKernel_nextIncrement_le_futureUnit
          b hn hbCont hbMono) hratioNonneg

theorem iwaniecWeightedLogKernelIntegral_le_logLogIncrement
    (b : Real → Real) {B A : Nat} (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbCont : ContinuousOn b
      (Set.Icc (((B - 1 : Nat) : Real)) (A : Real)))
    (hbMono : MonotoneOn b
      (Set.Icc (((B - 1 : Nat) : Real)) (A : Real))) :
    iwaniecWeightedLogKernelIntegral b ((B - 1 : Nat) : Real) (A : Real) ≤
      iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A := by
  have hkernelCont : ContinuousOn iwaniecLogKernel
      (Set.Icc (((B - 1 : Nat) : Real)) (A : Real)) := by
    apply iwaniecLogKernel_continuousOn_Ioi_one.mono
    intro x hx
    have hpred : (2 : Real) ≤ ((B - 1 : Nat) : Real) := by
      norm_cast
      omega
    exact lt_of_lt_of_le one_lt_two (hpred.trans hx.1)
  have hfCont : ContinuousOn
      (fun x => b x * iwaniecLogKernel x)
      (Set.Icc (((B - 1 : Nat) : Real)) (A : Real)) := by
    simpa only [Pi.mul_apply] using! hbCont.mul hkernelCont
  unfold iwaniecWeightedLogKernelIntegral
  rw [← sum_unitInterval_integrals
    (fun x => b x * iwaniecLogKernel x) hBA hfCont]
  unfold iwaniecLogLogIncrementWeightedInterval
  apply Finset.sum_le_sum
  intro n hn
  have hnData := Finset.mem_Icc.mp hn
  apply iwaniecWeightedLogKernel_pastUnit_le_increment b
    (hB.trans hnData.1)
  · apply hbCont.mono
    intro x hx
    exact ⟨by
      have hglobal : ((B - 1 : Nat) : Real) ≤ ((n - 1 : Nat) : Real) := by
        norm_cast
        omega
      exact hglobal.trans hx.1, hx.2.trans (by exact_mod_cast hnData.2)⟩
  · apply hbMono.mono
    intro x hx
    exact ⟨by
      have hglobal : ((B - 1 : Nat) : Real) ≤ ((n - 1 : Nat) : Real) := by
        norm_cast
        omega
      exact hglobal.trans hx.1, hx.2.trans (by exact_mod_cast hnData.2)⟩

theorem iwaniecLogLogIncrement_le_weightedLogKernelIntegral
    (b : Real → Real) {B A : Nat} {rho : Real}
    (hB : 3 ≤ B) (hBA : B ≤ A) (hrho : 0 ≤ rho)
    (hbCont : ContinuousOn b
      (Set.Icc (B : Real) ((A + 1 : Nat) : Real)))
    (hbMono : MonotoneOn b
      (Set.Icc (B : Real) ((A + 1 : Nat) : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) ((A + 1 : Nat) : Real),
      0 ≤ b x)
    (hratio : ∀ k : Nat, B - 1 ≤ k →
      iwaniecLogKernelTwoStepRatio k ≤ rho) :
    iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A ≤
      rho * iwaniecWeightedLogKernelIntegral b (B : Real) (A + 1 : Nat) := by
  have hkernelCont : ContinuousOn iwaniecLogKernel
      (Set.Icc (B : Real) ((A + 1 : Nat) : Real)) := by
    apply iwaniecLogKernel_continuousOn_Ioi_one.mono
    intro x hx
    have hBReal : (3 : Real) ≤ B := by exact_mod_cast hB
    exact lt_of_lt_of_le (by norm_num : (1 : Real) < 3) (hBReal.trans hx.1)
  have hfCont : ContinuousOn
      (fun x => b x * iwaniecLogKernel x)
      (Set.Icc (B : Real) ((A + 1 : Nat) : Real)) := by
    simpa only [Pi.mul_apply] using! hbCont.mul hkernelCont
  have hsum :
      iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A ≤
        ∑ n ∈ Finset.Icc B A,
          rho * iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) := by
    unfold iwaniecLogLogIncrementWeightedInterval
    apply Finset.sum_le_sum
    intro n hn
    have hnData := Finset.mem_Icc.mp hn
    have hBn : (B : Real) ≤ (n : Real) := by exact_mod_cast hnData.1
    have hnSuccA : ((n + 1 : Nat) : Real) ≤ ((A + 1 : Nat) : Real) := by
      exact_mod_cast (show n + 1 ≤ A + 1 by omega)
    have hunitCont : ContinuousOn b
        (Set.Icc (n : Real) ((n + 1 : Nat) : Real)) := by
      apply hbCont.mono
      intro x hx
      exact ⟨hBn.trans hx.1, hx.2.trans hnSuccA⟩
    have hunitMono : MonotoneOn b
        (Set.Icc (n : Real) ((n + 1 : Nat) : Real)) := by
      apply hbMono.mono
      intro x hx
      exact ⟨hBn.trans hx.1, hx.2.trans hnSuccA⟩
    have hlocal := iwaniecWeightedIncrement_le_ratio_mul_futureUnit b
      (hB.trans hnData.1)
      (hbNonneg n ⟨hBn,
        by exact_mod_cast (show n ≤ A + 1 by omega)⟩)
      hunitCont hunitMono
    have hunitNonneg : 0 ≤
        iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) := by
      unfold iwaniecWeightedLogKernelIntegral
      apply intervalIntegral.integral_nonneg (by norm_cast; omega)
      intro x hx
      have hnA : ((n + 1 : Nat) : Real) ≤ ((A + 1 : Nat) : Real) := by
        exact_mod_cast (show n + 1 ≤ A + 1 by omega)
      exact mul_nonneg
        (hbNonneg x ⟨hBn.trans hx.1, hx.2.trans hnA⟩)
        (iwaniecLogKernel_pos (by
          have hBReal : (3 : Real) ≤ B := by exact_mod_cast hB
          exact lt_of_lt_of_le (by norm_num : (1 : Real) < 3)
            (hBReal.trans (hBn.trans hx.1)))).le
    exact hlocal.trans (mul_le_mul_of_nonneg_right
      (hratio (n - 1) (by omega)) hunitNonneg)
  calc
    iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A ≤
        ∑ n ∈ Finset.Icc B A,
          rho * iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) :=
      hsum
    _ = rho * ∑ n ∈ Finset.Icc B A,
        iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat) := by
      rw [Finset.mul_sum]
    _ = rho * iwaniecWeightedLogKernelIntegral b (B : Real) (A + 1 : Nat) := by
      apply congrArg (fun value : Real => rho * value)
      have hpartition := sum_unitInterval_integrals
        (fun x => b x * iwaniecLogKernel x)
        (B := B + 1) (A := A + 1) (by omega)
        (by
          simpa using hfCont)
      have hshift := sum_Icc_succ_shift
        (fun m => iwaniecWeightedLogKernelIntegral b
          ((m - 1 : Nat) : Real) (m : Real)) hBA
      calc
        (∑ n ∈ Finset.Icc B A,
            iwaniecWeightedLogKernelIntegral b (n : Real) (n + 1 : Nat)) =
          ∑ m ∈ Finset.Icc (B + 1) (A + 1),
            iwaniecWeightedLogKernelIntegral b
              ((m - 1 : Nat) : Real) (m : Real) := by
            simpa using hshift
        _ = iwaniecWeightedLogKernelIntegral b (B : Real) (A + 1 : Nat) := by
          simpa [iwaniecWeightedLogKernelIntegral] using hpartition

/-- Qualitative main-term sandwich with the exact paper kernel.  The two
one-unit endpoint shifts are explicit and the multiplicative distortion is
uniformly `1 + delta` once the lower endpoint is large. -/
theorem eventually_iwaniecWeightedIntegral_logIncrement_sandwich
    {delta : Real} (hdelta : 0 < delta) :
    ∃ B₀ : Nat, ∀ B A : Nat, ∀ b : Real → Real,
      B₀ ≤ B → B ≤ A →
      ContinuousOn b
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) →
      MonotoneOn b
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) →
      (∀ x ∈ Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real),
        0 ≤ b x) →
      iwaniecWeightedLogKernelIntegral b ((B - 1 : Nat) : Real) (A : Real) ≤
        iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A ∧
      iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A ≤
        (1 + delta) *
          iwaniecWeightedLogKernelIntegral b (B : Real) (A + 1 : Nat) := by
  have hratioEvent :=
    eventually_iwaniecLogKernelTwoStepRatio_le_one_add hdelta
  rw [eventually_atTop] at hratioEvent
  obtain ⟨K₀, hK₀⟩ := hratioEvent
  refine ⟨max 3 (K₀ + 1), ?_⟩
  intro B A b hB hBA hbCont hbMono hbNonneg
  have hBThree : 3 ≤ B :=
    (Nat.le_max_left 3 (K₀ + 1)).trans hB
  have hBK : K₀ + 1 ≤ B :=
    (Nat.le_max_right 3 (K₀ + 1)).trans hB
  constructor
  · apply iwaniecWeightedLogKernelIntegral_le_logLogIncrement b
      hBThree hBA
    · apply hbCont.mono
      intro x hx
      exact ⟨hx.1, hx.2.trans (by exact_mod_cast (show A ≤ A + 1 by omega))⟩
    · apply hbMono.mono
      intro x hx
      exact ⟨hx.1, hx.2.trans (by exact_mod_cast (show A ≤ A + 1 by omega))⟩
  · apply iwaniecLogLogIncrement_le_weightedLogKernelIntegral b
      hBThree hBA (by linarith)
    · apply hbCont.mono
      intro x hx
      have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      exact ⟨hpred.trans hx.1, hx.2⟩
    · apply hbMono.mono
      intro x hx
      have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      exact ⟨hpred.trans hx.1, hx.2⟩
    · intro x hx
      apply hbNonneg x
      have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      exact ⟨hpred.trans hx.1, hx.2⟩
    · intro k hk
      apply hK₀
      omega

/-- Qualitative weighted-prime version of Iwaniec 1971, Lemma 13.  It keeps
the endpoint shifts explicit and isolates the Mertens error as the additive
`2 * epsilon * b(A)` term. -/
theorem eventually_iwaniecWeightedPrimeIntegral_sandwich
    {epsilon delta : Real} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ B₀ : Nat, ∀ B A : Nat, ∀ b : Real → Real,
      B₀ ≤ B → B ≤ A →
      ContinuousOn b
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) →
      MonotoneOn b
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) →
      (∀ x ∈ Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real),
        0 ≤ b x) →
      iwaniecWeightedLogKernelIntegral b ((B - 1 : Nat) : Real) (A : Real) -
          2 * epsilon * b A ≤
        iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A ∧
      iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A ≤
        (1 + delta) *
            iwaniecWeightedLogKernelIntegral b (B : Real) (A + 1 : Nat) +
          2 * epsilon * b A := by
  obtain ⟨B₁, hB₁⟩ :=
    eventually_iwaniecWeightedIntegral_logIncrement_sandwich hdelta
  obtain ⟨B₂, hB₂⟩ :=
    eventually_iwaniecPrimeReciprocalWeightedInterval_sub_logAbel_le
      hepsilon
  refine ⟨max B₁ (B₂ + 1), ?_⟩
  intro B A b hB hBA hbCont hbMono hbNonneg
  have hmain := hB₁ B A b ((Nat.le_max_left B₁ (B₂ + 1)).trans hB)
    hBA hbCont hbMono hbNonneg
  have hdiscNonneg : ∀ n ∈ Finset.Icc B A, 0 ≤ b n := by
    intro n hn
    have hnData := Finset.mem_Icc.mp hn
    apply hbNonneg n
    constructor
    · have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      exact hpred.trans (by exact_mod_cast hnData.1)
    · exact_mod_cast (show n ≤ A + 1 by omega)
  have hdiscIncreasing :
      ∀ n ∈ Finset.Ico B A,
        b (n : Real) ≤ b ((n + 1 : Nat) : Real) := by
    intro n hn
    have hnData := Finset.mem_Ico.mp hn
    apply hbMono
    · constructor
      · have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
          norm_cast
          omega
        exact hpred.trans (by exact_mod_cast hnData.1)
      · exact_mod_cast (show n ≤ A + 1 by omega)
    · constructor
      · have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
          norm_cast
          omega
        exact hpred.trans (by exact_mod_cast (show B ≤ n + 1 by omega))
      · exact_mod_cast (show n + 1 ≤ A + 1 by omega)
    · exact_mod_cast (show n ≤ n + 1 by omega)
  have herror := hB₂ B A (fun n => b n)
    ((Nat.le_max_right B₁ (B₂ + 1)).trans hB)
    hBA hdiscNonneg hdiscIncreasing
  rw [iwaniecPrimeReciprocalLogAbel_eq_logLogIncrementWeightedInterval
    (fun n => b n) hBA] at herror
  rw [abs_le] at herror
  constructor <;> linarith [hmain.1, hmain.2, herror.1, herror.2]

/-- Target-interval form: the only non-Mertens losses are the arbitrarily
small multiplicative distortion and the explicit final unit interval. -/
theorem eventually_iwaniecWeightedPrimeIntegral_target_bounds
    {epsilon delta : Real} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ B₀ : Nat, ∀ B A : Nat, ∀ b : Real → Real,
      B₀ ≤ B → B ≤ A →
      ContinuousOn b
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) →
      MonotoneOn b
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) →
      (∀ x ∈ Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real),
        0 ≤ b x) →
      iwaniecWeightedLogKernelIntegral b (B : Real) (A : Real) -
          2 * epsilon * b A ≤
        iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A ∧
      iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A ≤
        iwaniecWeightedLogKernelIntegral b (B : Real) (A : Real) +
          delta * iwaniecWeightedLogKernelIntegral b (B : Real) (A : Real) +
          (1 + delta) *
            iwaniecWeightedLogKernelIntegral b (A : Real) (A + 1 : Nat) +
          2 * epsilon * b A := by
  obtain ⟨B₀, hB₀⟩ :=
    eventually_iwaniecWeightedPrimeIntegral_sandwich hepsilon hdelta
  refine ⟨max 3 B₀, ?_⟩
  intro B A b hB hBA hbCont hbMono hbNonneg
  have hBThree : 3 ≤ B := (Nat.le_max_left 3 B₀).trans hB
  have hBBase : B₀ ≤ B := (Nat.le_max_right 3 B₀).trans hB
  have hsandwich := hB₀ B A b hBBase hBA hbCont hbMono hbNonneg
  let f := fun x : Real => b x * iwaniecLogKernel x
  have hfCont : ContinuousOn f
      (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) := by
    have hkernelCont : ContinuousOn iwaniecLogKernel
        (Set.Icc (((B - 1 : Nat) : Real)) ((A + 1 : Nat) : Real)) := by
      apply iwaniecLogKernel_continuousOn_Ioi_one.mono
      intro x hx
      have hpred : (2 : Real) ≤ ((B - 1 : Nat) : Real) := by
        norm_cast
        omega
      exact lt_of_lt_of_le one_lt_two (hpred.trans hx.1)
    dsimp [f]
    simpa only [Pi.mul_apply] using! hbCont.mul hkernelCont
  have hleftNonneg :
      0 ≤ iwaniecWeightedLogKernelIntegral b
        ((B - 1 : Nat) : Real) (B : Real) := by
    unfold iwaniecWeightedLogKernelIntegral
    apply intervalIntegral.integral_nonneg (by norm_cast; omega)
    intro x hx
    exact mul_nonneg (hbNonneg x ⟨hx.1,
      hx.2.trans (by exact_mod_cast (show B ≤ A + 1 by omega))⟩)
      (iwaniecLogKernel_pos (by
        have hpred : (2 : Real) ≤ ((B - 1 : Nat) : Real) := by
          norm_cast
          omega
        exact lt_of_lt_of_le one_lt_two (hpred.trans hx.1))).le
  have hpastSplit :
      iwaniecWeightedLogKernelIntegral b ((B - 1 : Nat) : Real) (A : Real) =
        iwaniecWeightedLogKernelIntegral b ((B - 1 : Nat) : Real) (B : Real) +
          iwaniecWeightedLogKernelIntegral b (B : Real) (A : Real) := by
    unfold iwaniecWeightedLogKernelIntegral
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply ContinuousOn.intervalIntegrable
      have horder : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      rw [Set.uIcc_of_le horder]
      apply hfCont.mono
      intro x hx
      exact ⟨hx.1, hx.2.trans (by exact_mod_cast (show B ≤ A + 1 by omega))⟩
    · apply ContinuousOn.intervalIntegrable
      have horder : (B : Real) ≤ (A : Real) := by exact_mod_cast hBA
      rw [Set.uIcc_of_le horder]
      apply hfCont.mono
      intro x hx
      have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      exact ⟨hpred.trans hx.1,
        hx.2.trans (by exact_mod_cast (show A ≤ A + 1 by omega))⟩
  have hfutureSplit :
      iwaniecWeightedLogKernelIntegral b (B : Real) (A + 1 : Nat) =
        iwaniecWeightedLogKernelIntegral b (B : Real) (A : Real) +
          iwaniecWeightedLogKernelIntegral b (A : Real) (A + 1 : Nat) := by
    unfold iwaniecWeightedLogKernelIntegral
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply ContinuousOn.intervalIntegrable
      have horder : (B : Real) ≤ (A : Real) := by exact_mod_cast hBA
      rw [Set.uIcc_of_le horder]
      apply hfCont.mono
      intro x hx
      have hpred : ((B - 1 : Nat) : Real) ≤ (B : Real) := by
        norm_cast
        omega
      exact ⟨hpred.trans hx.1,
        hx.2.trans (by exact_mod_cast (show A ≤ A + 1 by omega))⟩
    · apply ContinuousOn.intervalIntegrable
      have horder : (A : Real) ≤ ((A + 1 : Nat) : Real) := by
        norm_cast
        omega
      rw [Set.uIcc_of_le horder]
      apply hfCont.mono
      intro x hx
      have hpred : ((B - 1 : Nat) : Real) ≤ (A : Real) := by
        norm_cast
        omega
      exact ⟨hpred.trans hx.1, hx.2⟩
  rw [hpastSplit] at hsandwich
  rw [hfutureSplit] at hsandwich
  constructor
  · linarith [hsandwich.1]
  · nlinarith [hsandwich.2]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMonotoneWeightedKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecLogKernel_intervalIntegrable {a c : Real} (ha : 1 < a) (hc : 1 < c) :
    IntervalIntegrable iwaniecLogKernel volume a c := by
  apply ContinuousOn.intervalIntegrable
  apply iwaniecLogKernel_continuousOn_Ioi_one.mono
  intro x hx
  exact (lt_min ha hc).trans_le hx.1

/-- The source requires monotonicity, not continuity of the weight.
Monotone weights are integrable on the exact closed interval in question. -/
theorem iwaniecMonotoneWeightedLogKernel_intervalIntegrable (b : Real → Real) {a c : Real}
    (ha : 1 < a) (hac : a ≤ c) (hb : MonotoneOn b (Set.Icc a c)) :
    IntervalIntegrable (fun x => b x * iwaniecLogKernel x) volume a c := by
  have hbi : IntervalIntegrable b volume a c := by
    apply MonotoneOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hac] using hb
  apply hbi.mul_continuousOn
  apply iwaniecLogKernel_continuousOn_Ioi_one.mono
  intro x hx
  rw [Set.uIcc_of_le hac] at hx
  exact ha.trans_le hx.1

theorem iwaniecMonotoneWeightedLogKernel_bounds (b : Real → Real) {a c : Real}
    (ha : 1 < a) (hac : a ≤ c) (hb : MonotoneOn b (Set.Icc a c)) :
    b a * (∫ x in a..c, iwaniecLogKernel x) ≤ iwaniecWeightedLogKernelIntegral b a c ∧
      iwaniecWeightedLogKernelIntegral b a c ≤ b c * (∫ x in a..c, iwaniecLogKernel x) := by
  have hiK := iwaniecLogKernel_intervalIntegrable ha (ha.trans_le hac)
  have hi := iwaniecMonotoneWeightedLogKernel_intervalIntegrable b ha hac hb
  have hlo := intervalIntegral.integral_mono_on hac (hiK.const_mul (b a)) hi (by
    intro x hx
    exact mul_le_mul_of_nonneg_right (hb ⟨le_rfl, hac⟩ hx hx.1) (iwaniecLogKernel_pos (ha.trans_le hx.1)).le)
  have hhi := intervalIntegral.integral_mono_on hac hi (hiK.const_mul (b c)) (by
    intro x hx
    exact mul_le_mul_of_nonneg_right (hb hx ⟨hac, le_rfl⟩ hx.2) (iwaniecLogKernel_pos (ha.trans_le hx.1)).le)
  rw [intervalIntegral.integral_const_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- The full local quadrature defect is paid by the actual increment of
the weight, which telescopes; no A+1 endpoint is introduced in the final sum. -/
theorem iwaniecMonotoneWeightedLogKernel_unit_error (b : Real → Real) {n : Nat} (hn : 2 ≤ n)
    (hb : MonotoneOn b (Set.Icc (n : Real) ((n + 1 : Nat) : Real))) :
    0 ≤ b (n + 1 : Nat) * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) -
      iwaniecWeightedLogKernelIntegral b n (n + 1 : Nat) ∧
    b (n + 1 : Nat) * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) -
      iwaniecWeightedLogKernelIntegral b n (n + 1 : Nat) ≤
        (b (n + 1 : Nat) - b n) * iwaniecLogKernel n := by
  have hn0 : (1 : Real) < n := by exact_mod_cast (show 1 < n by omega)
  have hnc : (n : Real) ≤ ((n + 1 : Nat) : Real) := by exact_mod_cast Nat.le_succ n
  have h := iwaniecMonotoneWeightedLogKernel_bounds b hn0 hnc hb
  have hw := iwaniecLogLogIncrement_eq_intervalIntegral (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hw
  rw [← hw] at h
  have hdelta : 0 ≤ b (n + 1 : Nat) - b n :=
    sub_nonneg.mpr (hb ⟨le_rfl, hnc⟩ ⟨hnc, le_rfl⟩ hnc)
  have hK := logLogIncrement_le_iwaniecLogKernel_at_pred (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hK
  have hmul := mul_le_mul_of_nonneg_left hK hdelta
  constructor <;> nlinarith [h.1, h.2]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecWeightedQuadratureError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- Quantitative discrete-to-integral error with the original endpoints.
The weight is only assumed nonnegative and increasing on [B,A]. -/
theorem iwaniecWeightedLogLog_quadrature_bounds (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbMono : MonotoneOn b (Set.Icc (B : Real) (A : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) (A : Real), 0 ≤ b x) :
    0 ≤ iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A ∧
    iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A ≤
      b A * iwaniecLogKernel ((B - 1 : Nat) : Real) := by
  revert hbMono hbNonneg
  induction A, hBA using Nat.le_induction with
  | base =>
      intro _hbMono hbNonneg
      have hb : 0 ≤ b B := hbNonneg B ⟨le_rfl, le_rfl⟩
      have hK := iwaniecLogKernel_pos (x := (B : Real)) (by exact_mod_cast (show 1 < B by omega))
      have hlow := iwaniecLogKernel_at_nat_le_logLogIncrement hB
      have hhigh := logLogIncrement_le_iwaniecLogKernel_at_pred hB
      simp only [iwaniecLogLogIncrementWeightedInterval, Finset.Icc_self, Finset.sum_singleton,
        iwaniecWeightedLogKernelIntegral, intervalIntegral.integral_same, sub_zero]
      exact ⟨mul_nonneg hb (hK.le.trans hlow), mul_le_mul_of_nonneg_left hhigh hb⟩
  | succ A hBA ih =>
      intro hbMono hbNonneg
      have hBAreal : (B : Real) ≤ (A : Real) := by exact_mod_cast hBA
      have hAsucc : (A : Real) ≤ ((A + 1 : Nat) : Real) := by exact_mod_cast Nat.le_succ A
      have hprevSet : Set.Icc (B : Real) A ⊆ Set.Icc (B : Real) (A + 1 : Nat) := by
        intro x hx
        exact ⟨hx.1, hx.2.trans hAsucc⟩
      have hunitSet : Set.Icc (A : Real) (A + 1 : Nat) ⊆ Set.Icc (B : Real) (A + 1 : Nat) := by
        intro x hx
        exact ⟨hBAreal.trans hx.1, hx.2⟩
      have hprev := ih (hbMono.mono hprevSet) (fun x hx => hbNonneg x (hprevSet hx))
      have hunitMono := hbMono.mono hunitSet
      have hunit := iwaniecMonotoneWeightedLogKernel_unit_error b (n := A) (by omega) hunitMono
      have hBreal : (1 : Real) < B := by exact_mod_cast (show 1 < B by omega)
      have hAreal : (1 : Real) < A := hBreal.trans_le hBAreal
      have hiPrev := iwaniecMonotoneWeightedLogKernel_intervalIntegrable b hBreal hBAreal (hbMono.mono hprevSet)
      have hiUnit := iwaniecMonotoneWeightedLogKernel_intervalIntegrable b hAreal hAsucc hunitMono
      have hIntegral := intervalIntegral.integral_add_adjacent_intervals hiPrev hiUnit
      change iwaniecWeightedLogKernelIntegral b B A + iwaniecWeightedLogKernelIntegral b A (A + 1 : Nat) =
        iwaniecWeightedLogKernelIntegral b B (A + 1 : Nat) at hIntegral
      have hSum : iwaniecLogLogIncrementWeightedInterval (fun n => b n) B (A + 1) =
          iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A +
            b (A + 1 : Nat) * (iwaniecLogLogValue (A + 1) - iwaniecLogLogValue A) := by
        unfold iwaniecLogLogIncrementWeightedInterval
        rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
      have hId : iwaniecLogLogIncrementWeightedInterval (fun n => b n) B (A + 1) -
          iwaniecWeightedLogKernelIntegral b B (A + 1 : Nat) =
        (iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A) +
        (b (A + 1 : Nat) * (iwaniecLogLogValue (A + 1) - iwaniecLogLogValue A) -
          iwaniecWeightedLogKernelIntegral b A (A + 1 : Nat)) := by rw [hSum, ← hIntegral]; ring
      have hK : iwaniecLogKernel A ≤ iwaniecLogKernel ((B - 1 : Nat) : Real) := by
        apply iwaniecLogKernel_antitoneOn_Ici_two
        · change (2 : Real) ≤ ((B - 1 : Nat) : Real)
          exact_mod_cast (show 2 ≤ B - 1 by omega)
        · change (2 : Real) ≤ (A : Real)
          exact_mod_cast (show 2 ≤ A by omega)
        · exact_mod_cast (show B - 1 ≤ A by omega)
      have hdelta : 0 ≤ b (A + 1 : Nat) - b A :=
        sub_nonneg.mpr (hunitMono ⟨le_rfl, hAsucc⟩ ⟨hAsucc, le_rfl⟩ hAsucc)
      have hLocal := hunit.2.trans (mul_le_mul_of_nonneg_left hK hdelta)
      rw [hId]
      constructor
      · exact add_nonneg hprev.1 hunit.1
      · calc
          _ ≤ b A * iwaniecLogKernel ((B - 1 : Nat) : Real) +
              (b (A + 1 : Nat) - b A) * iwaniecLogKernel ((B - 1 : Nat) : Real) := add_le_add hprev.2 hLocal
          _ = _ := by ring

theorem iwaniecWeightedLogLog_quadrature_error (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbMono : MonotoneOn b (Set.Icc (B : Real) (A : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) (A : Real), 0 ≤ b x) :
    |iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A| ≤
      b A / (((B - 1 : Nat) : Real) * Real.log ((B - 1 : Nat) : Real)) := by
  have h := iwaniecWeightedLogLog_quadrature_bounds b hB hBA hbMono hbNonneg
  rw [abs_of_nonneg h.1]
  simpa only [iwaniecLogKernel, mul_one_div] using h.2

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQuadratureSourceRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecQuadratureSourceConstant : Real := (2 / Real.log 2) * Real.exp 1

theorem iwaniecQuadratureSourceConstant_pos : 0 < iwaniecQuadratureSourceConstant := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold iwaniecQuadratureSourceConstant
  positivity

theorem iwaniecLogKernel_pred_inverse_bound {x : Real} (hx : 3 ≤ x) :
    iwaniecLogKernel (x - 1) ≤ (2 / Real.log 2) * (1 / x) := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < x - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (x - 1) := Real.log_le_log (by norm_num) (by linarith)
  have hlogp : 0 < Real.log (x - 1) := hlog2.trans_le hlog
  have hden : x * Real.log 2 ≤ 2 * ((x - 1) * Real.log (x - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right (show x ≤ 2 * (x - 1) by linarith) hlog2.le
    have h2 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (x - 1) by positivity)
    nlinarith
  unfold iwaniecLogKernel
  calc
    _ ≤ 2 / (x * Real.log 2) := (div_le_div_iff₀ (mul_pos hp hlogp) (mul_pos hx0 hlog2)).mpr (by simpa only [one_mul] using hden)
    _ = _ := by ring

theorem iwaniec_inverse_le_sqrt_log_exponential {x : Real} (hx : 1 ≤ x) :
    1 / x ≤ Real.exp 1 * Real.exp (-Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs := Real.sq_sqrt hL
  have hroot : Real.sqrt (Real.log x) ≤ Real.log x + 1 := by
    nlinarith [sq_nonneg (Real.sqrt (Real.log x) - 1)]
  calc
    _ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx0, one_div]
    _ ≤ Real.exp (1 + -Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_add _ _

theorem iwaniecLogKernel_pred_source_rate {x : Real} (hx : 3 ≤ x) :
    iwaniecLogKernel (x - 1) ≤ iwaniecQuadratureSourceConstant * Real.exp (-Real.sqrt (Real.log x)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ (2 / Real.log 2) * (1 / x) := iwaniecLogKernel_pred_inverse_bound hx
    _ ≤ (2 / Real.log 2) * (Real.exp 1 * Real.exp (-Real.sqrt (Real.log x))) :=
      mul_le_mul_of_nonneg_left (iwaniec_inverse_le_sqrt_log_exponential (by linarith)) (by positivity)
    _ = _ := by unfold iwaniecQuadratureSourceConstant; ring

/-- The quadrature part alone now has the exact exponential scale in
source Lemma 13, for integer endpoints. The prime remainder is separate. -/
theorem iwaniecWeightedLogLog_quadrature_source_error (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbMono : MonotoneOn b (Set.Icc (B : Real) (A : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) (A : Real), 0 ≤ b x) :
    |iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A| ≤
      iwaniecQuadratureSourceConstant * b A * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  have h := iwaniecWeightedLogLog_quadrature_bounds b hB hBA hbMono hbNonneg
  have hBreal : (3 : Real) ≤ B := by exact_mod_cast hB
  have hK := iwaniecLogKernel_pred_source_rate hBreal
  have hpred : ((B - 1 : Nat) : Real) = (B : Real) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
  rw [← hpred] at hK
  have hbA : 0 ≤ b A := hbNonneg A ⟨by exact_mod_cast hBA, le_rfl⟩
  rw [abs_of_nonneg h.1]
  calc
    _ ≤ b A * iwaniecLogKernel ((B - 1 : Nat) : Real) := h.2
    _ ≤ b A * (iwaniecQuadratureSourceConstant * Real.exp (-Real.sqrt (Real.log (B : Real)))) :=
      mul_le_mul_of_nonneg_left hK hbA
    _ = _ := by ring

theorem iwaniecWeightedPrimeIntegral_isolated_source_error (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbMono : MonotoneOn b (Set.Icc (B : Real) (A : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) (A : Real), 0 ≤ b x) :
    |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A -
        (∫ x in (B : Real)..(A : Real), b x / (x * Real.log x)) -
        iwaniecPrimeReciprocalRemainderAbel (fun n => b n) B A| ≤
      iwaniecQuadratureSourceConstant * b A * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  have h := iwaniecWeightedLogLog_quadrature_source_error b hB hBA hbMono hbNonneg
  have hi : iwaniecWeightedLogKernelIntegral b B A =
      ∫ x in (B : Real)..(A : Real), b x / (x * Real.log x) := by
    unfold iwaniecWeightedLogKernelIntegral
    apply intervalIntegral.integral_congr
    intro x _hx
    unfold iwaniecLogKernel
    ring
  rw [hi] at h
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_logLogIncrement_add_remainder (fun n => b n) hBA]
  convert h using 1 <;> congr 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecEulerLogError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecEulerLogRemainder (N : Nat) : Real :=
  Real.log (Erdos696.Mertens.mertensProd N) + Real.log (Real.log (N : Real)) +
    Real.eulerMascheroniConstant

theorem iwaniecEulerLogRemainder_eq (N : Nat) :
    iwaniecEulerLogRemainder N = -iwaniecPrimeReciprocalRemainder N +
      (Erdos696.Mertens.mertensH' - Erdos696.Mertens.mertensTail N) := by
  unfold iwaniecEulerLogRemainder
  rw [Erdos696.Mertens.log_mertensProd_eq]
  unfold iwaniecPrimeReciprocalRemainder Erdos696.Mertens.meisselMertensConstant
  ring

theorem exists_iwaniecEulerLogRemainder_unit_error :
    ∃ C : Real, 0 < C ∧ ∀ N : Nat, 1 ≤ N →
      |iwaniecEulerLogRemainder N| ≤ C * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  obtain ⟨A, hA, hprime⟩ := exists_iwaniecPrimeReciprocalRemainder_unit_error_all
  refine ⟨A + Real.exp 1, by positivity, ?_⟩
  intro N hN
  have htail := (iwaniecMertensTail_limit_bound hN).2
  have hrate := iwaniec_inverse_le_sqrt_log_exponential (show (1 : Real) ≤ N by exact_mod_cast hN)
  rw [iwaniecEulerLogRemainder_eq]
  calc
    _ ≤ |-iwaniecPrimeReciprocalRemainder N| +
        |Erdos696.Mertens.mertensH' - Erdos696.Mertens.mertensTail N| := abs_add_le _ _
    _ ≤ A * Real.exp (-Real.sqrt (Real.log (N : Real))) +
        Real.exp 1 * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
      rw [abs_neg]
      exact add_le_add (hprime N) (htail.trans hrate)
    _ = _ := by ring

theorem iwaniec_mertensProd_pos (N : Nat) : 0 < Erdos696.Mertens.mertensProd N := by
  unfold Erdos696.Mertens.mertensProd
  apply Finset.prod_pos
  intro p hp
  exact Erdos696.Mertens.one_sub_inv_prime_pos p (Finset.mem_filter.mp hp).2

theorem iwaniecEulerLogRemainder_exp_identity {N : Nat} (hN : 2 ≤ N) :
    Erdos696.Mertens.mertensProd N =
      (Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : Real)) *
        Real.exp (iwaniecEulerLogRemainder N) := by
  have hlog : 0 < Real.log (N : Real) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hprod := iwaniec_mertensProd_pos N
  have hcancel : Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  unfold iwaniecEulerLogRemainder
  rw [Real.exp_add, Real.exp_add, Real.exp_log hprod, Real.exp_log hlog]
  calc
    _ = Erdos696.Mertens.mertensProd N *
        (Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant) := by rw [hcancel, mul_one]
    _ = _ := by field_simp [hlog.ne'] <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecEulerProductError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology
open scoped BigOperators


theorem iwaniecEulerConstant_pos_le_one :
    0 < Real.exp (-Real.eulerMascheroniConstant) ∧ Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  linarith [Real.one_half_lt_eulerMascheroniConstant]

theorem exists_iwaniecMertensProd_unit_error_eventual :
    ∃ C : Real, ∃ N₀ : Nat, 0 < C ∧ 4 ≤ N₀ ∧ ∀ N : Nat, N₀ ≤ N →
      |Erdos696.Mertens.mertensProd N - Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : Real)| ≤
        C * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  obtain ⟨A, hA, hlogerr⟩ := exists_iwaniecEulerLogRemainder_unit_error
  have hlim : Tendsto (fun N : Nat => A * Real.exp (-Real.sqrt (Real.log (N : Real)))) atTop (nhds 0) := by
    have hh := (tendsto_iwaniecRootLogDecay (a := 1) (by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, iwaniecRootLogDecay, neg_one_mul, mul_zero] using hh.const_mul A
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hlim.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num)))
  refine ⟨2 * A, max 4 N₁, by positivity, le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : N₁ ≤ N := (le_max_right _ _).trans hN
  have he := hlogerr N (by omega)
  have hsmall : |iwaniecEulerLogRemainder N| ≤ 1 := he.trans (hN₁ N hN1).le
  have hlog : 1 ≤ Real.log (N : Real) := by
    have hNReal : (4 : Real) ≤ N := by exact_mod_cast hN4
    have harg : Real.exp 1 ≤ (N : Real) := Real.exp_one_lt_three.le.trans (by linarith)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) harg
  let c := Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : Real)
  have hc : 0 < c := div_pos (Real.exp_pos _) (by linarith)
  have hc1 : c ≤ 1 := (div_le_self (Real.exp_pos _).le hlog).trans iwaniecEulerConstant_pos_le_one.2
  have hexp := Real.abs_exp_sub_one_le hsmall
  have hidentity : Erdos696.Mertens.mertensProd N - c = c * (Real.exp (iwaniecEulerLogRemainder N) - 1) := by
    rw [iwaniecEulerLogRemainder_exp_identity (by omega : 2 ≤ N)]
    ring
  change |Erdos696.Mertens.mertensProd N - c| ≤ _
  rw [hidentity, abs_mul, abs_of_pos hc]
  calc
    _ ≤ c * (2 * |iwaniecEulerLogRemainder N|) := mul_le_mul_of_nonneg_left hexp hc.le
    _ ≤ 1 * (2 * (A * Real.exp (-Real.sqrt (Real.log (N : Real))))) :=
      mul_le_mul hc1 (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity) (by norm_num)
    _ = _ := by ring

theorem iwaniec_unit_error_extend_finite (f : Nat → Real) {A : Real} {N₀ : Nat}
    (hA : 0 < A) (hbound : ∀ N : Nat, N₀ ≤ N → |f N| ≤ A * Real.exp (-Real.sqrt (Real.log (N : Real)))) :
    ∃ C : Real, 0 < C ∧ ∀ N : Nat, |f N| ≤ C * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  let E := fun n : Nat => |f n| / Real.exp (-Real.sqrt (Real.log (n : Real)))
  let S := ∑ n ∈ Finset.range N₀, E n
  let C := A + 1 + S
  have hE : ∀ n, 0 ≤ E n := fun n => div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ => hE n)
  have hC : 0 < C := by dsimp [C]; linarith
  have hAC : A ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro N
  by_cases hn : N₀ ≤ N
  · exact (hbound N hn).trans (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  · have hterm : E N ≤ S := Finset.single_le_sum (fun n _ => hE n) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    have hEC : E N ≤ C := by dsimp [C]; linarith
    exact (div_le_iff₀ (Real.exp_pos _)).mp hEC

theorem exists_iwaniecMertensProd_unit_error_all :
    ∃ C : Real, 0 < C ∧ ∀ N : Nat,
      |Erdos696.Mertens.mertensProd N - Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : Real)| ≤
        C * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  obtain ⟨A, N₀, hA, _hN₀, hbound⟩ := exists_iwaniecMertensProd_unit_error_eventual
  exact iwaniec_unit_error_extend_finite _ hA hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperREuler -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The paper's literal R(z): all primes strictly below the real cutoff. -/
def iwaniecPaperR (z : Real) : Real :=
  ∏ p ∈ iwaniecStrictPrimePool z, (1 - (p : Real)⁻¹)

theorem iwaniecPaperR_pos (z : Real) : 0 < iwaniecPaperR z := by
  unfold iwaniecPaperR
  apply Finset.prod_pos
  intro p hp
  simpa only [one_div] using Erdos696.Mertens.one_sub_inv_prime_pos p (mem_iwaniecStrictPrimePool.mp hp).1

theorem iwaniecPaperR_le_one (z : Real) : iwaniecPaperR z ≤ 1 := by
  unfold iwaniecPaperR
  have hh : (∏ p ∈ iwaniecStrictPrimePool z, (1 - (p : Real)⁻¹)) ≤
      ∏ _p ∈ iwaniecStrictPrimePool z, (1 : Real) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have hpos : 0 < 1 - (p : Real)⁻¹ := by
        simpa only [one_div] using Erdos696.Mertens.one_sub_inv_prime_pos p (mem_iwaniecStrictPrimePool.mp hp).1
      exact hpos.le
    · intro p _hp
      have hp0 : 0 ≤ (p : Real)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      linarith
  simpa using hh

theorem iwaniecStrictPrimePool_eq_ceil_pred (z : Real) :
    iwaniecStrictPrimePool z = Nat.primesLE (Nat.ceil z - 1) := by
  ext p
  rw [mem_iwaniecStrictPrimePool, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hpz⟩
    have hh : p < Nat.ceil z := Nat.lt_ceil.mpr hpz
    exact ⟨by omega, hp⟩
  · rintro ⟨hbound, hp⟩
    have hceil : p < Nat.ceil z := by have hp2 := hp.two_le; omega
    exact ⟨hp, Nat.lt_ceil.mp hceil⟩

theorem iwaniecPaperR_eq_mertensProd (z : Real) :
    iwaniecPaperR z = Erdos696.Mertens.mertensProd (Nat.ceil z - 1) := by
  rw [iwaniecPaperR, iwaniecStrictPrimePool_eq_ceil_pred, Nat.primesLE_eq_filter_range]
  simp only [Erdos696.Mertens.mertensProd, one_div]

theorem iwaniecPaperR_eq_listEuler (z : Real) :
    iwaniecPaperR z = iwaniecListEulerProduct iwaniecReciprocalFactorWeight
      (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) := by
  rw [iwaniecListEulerProduct_descendingFactors]
  rfl

theorem iwaniecPaperR_suffix (z : Real)
    (i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length) :
    iwaniecListEulerProduct iwaniecReciprocalFactorWeight
      ((iwaniecDescendingFactors (iwaniecStrictPrimePool z)).drop (i.val + 1)) =
      iwaniecPaperR ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) := by
  rw [iwaniecStrictPrimeSuffix z i, ← iwaniecPaperR_eq_listEuler]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLogReciprocalRounding -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniec_half_le_log_two : (1 / 2 : Real) ≤ Real.log 2 := by
  have hh := Real.le_log_one_add_of_nonneg (show (0 : Real) ≤ 1 by norm_num)
  norm_num at hh
  linarith only [hh]

theorem iwaniec_log_reciprocal_nearby_bound {n x c : Real}
    (hx : 3 ≤ x) (hn : x - 1 ≤ n) (hnx : n ≤ x) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |c / Real.log n - c / Real.log x| ≤ 8 / x := by
  have hn2 : 2 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hx0 : 0 < x := by linarith
  have hln := Real.log_pos (show 1 < n by linarith)
  have hlx := Real.log_pos (show 1 < x by linarith)
  have hhalfN : (1 / 2 : Real) ≤ Real.log n :=
    iwaniec_half_le_log_two.trans (Real.log_le_log (by norm_num) hn2)
  have hlogs := Real.log_le_log hn0 hnx
  have hhalfX : (1 / 2 : Real) ≤ Real.log x := hhalfN.trans hlogs
  have hden := mul_le_mul hhalfN hhalfX (by norm_num : (0 : Real) ≤ 1 / 2) hln.le
  norm_num at hden
  have hdiff0 : 0 ≤ Real.log x - Real.log n := sub_nonneg.mpr hlogs
  have hdiff : Real.log x - Real.log n ≤ 1 / n := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hx0 hn0)
    rw [Real.log_div hx0.ne' hn0.ne'] at hh
    calc
      _ ≤ x / n - 1 := hh
      _ = (x - n) / n := by field_simp [hn0.ne']
      _ ≤ 1 / n := div_le_div_of_nonneg_right (by linarith only [hn]) hn0.le
  have hnum : c * (Real.log x - Real.log n) ≤ 1 / n := by
    have hh := mul_le_mul_of_nonneg_right hc1 hdiff0
    have hmul : c * (Real.log x - Real.log n) ≤ Real.log x - Real.log n := by simpa only [one_mul] using hh
    exact hmul.trans hdiff
  have heq : c / Real.log n - c / Real.log x =
      c * (Real.log x - Real.log n) / (Real.log n * Real.log x) := by
    field_simp [hln.ne', hlx.ne']
    <;> ring
  rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg hc0 hdiff0) (mul_nonneg hln.le hlx.le))]
  calc
    _ ≤ (1 / n) / (Real.log n * Real.log x) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg hln.le hlx.le)
    _ ≤ (1 / n) / (1 / 4) :=
      div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 / n) (by norm_num : (0 : Real) < 1 / 4) hden
    _ = 4 / n := by ring
    _ ≤ 8 / x := by
      apply (div_le_div_iff₀ hn0 hx0).mpr
      linarith only [hn, hx]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperRRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniec_ceil_pred_rounding {x : Real} (hx : 3 ≤ x) :
    2 ≤ Nat.ceil x - 1 ∧ x - 1 ≤ ((Nat.ceil x - 1 : Nat) : Real) ∧
      ((Nat.ceil x - 1 : Nat) : Real) < x := by
  have hceil : 3 ≤ Nat.ceil x := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have hcast : ((Nat.ceil x - 1 : Nat) : Real) = (Nat.ceil x : Real) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil x), Nat.cast_one]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hcast]
    linarith [Nat.le_ceil x]
  · rw [hcast]
    have hh := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    linarith

theorem exists_iwaniecPaperR_unit_error_high :
    ∃ C : Real, 0 < C ∧ ∀ x : Real, 3 ≤ x →
      |iwaniecPaperR x - Real.exp (-Real.eulerMascheroniConstant) / Real.log x| ≤
        C * Real.exp (-Real.sqrt (Real.log x)) := by
  obtain ⟨A, hA, hprod⟩ := exists_iwaniecMertensProd_unit_error_all
  refine ⟨Real.exp 1 * (A + 8), by positivity, ?_⟩
  intro x hx
  let N := Nat.ceil x - 1
  let c := Real.exp (-Real.eulerMascheroniConstant)
  let E := Real.exp (-Real.sqrt (Real.log x))
  obtain ⟨hN2, hNlow, hNhigh⟩ := iwaniec_ceil_pred_rounding hx
  have hNerror : |iwaniecPaperR x - c / Real.log (N : Real)| ≤
      A * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
    rw [iwaniecPaperR_eq_mertensProd]
    exact hprod N
  have hdecay := iwaniec_unit_decay_le_pred_envelope hx hNlow
  have hNrate : |iwaniecPaperR x - c / Real.log (N : Real)| ≤ A * (Real.exp 1 * E) :=
    hNerror.trans (mul_le_mul_of_nonneg_left hdecay hA.le)
  have hround := iwaniec_log_reciprocal_nearby_bound hx hNlow hNhigh.le
    iwaniecEulerConstant_pos_le_one.1.le iwaniecEulerConstant_pos_le_one.2
  have hinverse := iwaniec_inverse_le_sqrt_log_exponential (show 1 ≤ x by linarith)
  have hdrift : |c / Real.log (N : Real) - c / Real.log x| ≤ 8 * Real.exp 1 * E := by
    have hh := mul_le_mul_of_nonneg_left hinverse (show (0 : Real) ≤ 8 by norm_num)
    have hh' : 8 / x ≤ 8 * Real.exp 1 * E := by convert hh using 1 <;> ring
    exact hround.trans hh'
  have htri := abs_add_le (iwaniecPaperR x - c / Real.log (N : Real))
    (c / Real.log (N : Real) - c / Real.log x)
  rw [show iwaniecPaperR x - c / Real.log (N : Real) + (c / Real.log (N : Real) - c / Real.log x) =
    iwaniecPaperR x - c / Real.log x by ring] at htri
  have hh := htri.trans (add_le_add hNrate hdrift)
  convert hh using 1 <;> ring

/-- The actual strict real Euler product, with the coefficient-one
exponential rate used in the paper and with x=2 included. -/
theorem exists_iwaniecPaperR_unit_error :
    ∃ C : Real, 0 < C ∧ ∀ x : Real, 2 ≤ x →
      |iwaniecPaperR x - Real.exp (-Real.eulerMascheroniConstant) / Real.log x| ≤
        C * Real.exp (-Real.sqrt (Real.log x)) := by
  obtain ⟨A, hA, hlarge⟩ := exists_iwaniecPaperR_unit_error_high
  let E₃ := Real.exp (-Real.sqrt (Real.log (3 : Real)))
  let C := max A (3 / E₃)
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x hx
  by_cases hx3 : 3 ≤ x
  · exact (hlarge x hx3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hhalf : (1 / 2 : Real) ≤ Real.log x := iwaniec_half_le_log_two.trans (Real.log_le_log (by norm_num) hx)
    have hmain : Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≤ 2 := by
      apply (div_le_iff₀ hlog).mpr
      have hh := iwaniecEulerConstant_pos_le_one.2
      linarith only [hh, hhalf]
    have hsmall : |iwaniecPaperR x - Real.exp (-Real.eulerMascheroniConstant) / Real.log x| ≤ 3 := by
      have hh := abs_sub (iwaniecPaperR x) (Real.exp (-Real.eulerMascheroniConstant) / Real.log x)
      rw [abs_of_pos (iwaniecPaperR_pos x), abs_of_nonneg (div_nonneg (Real.exp_pos _).le hlog.le)] at hh
      have hR := iwaniecPaperR_le_one x
      linarith
    have hE : E₃ ≤ Real.exp (-Real.sqrt (Real.log x)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (Real.sqrt_le_sqrt (Real.log_le_log hx0 (le_of_not_ge hx3)))
    have hCsmall : 3 ≤ C * E₃ := (div_le_iff₀ (Real.exp_pos _)).mp (le_max_right A (3 / E₃))
    exact hsmall.trans (hCsmall.trans (mul_le_mul_of_nonneg_left hE hC.le))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicMainExact -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecReciprocalFactorWeight_bounds (pool : Finset Nat)
    (hprime : ∀ p ∈ pool, Nat.Prime p) :
    ∀ p ∈ iwaniecDescendingFactors pool, 0 ≤ iwaniecReciprocalFactorWeight p ∧ iwaniecReciprocalFactorWeight p ≤ 1 := by
  intro p hp
  have hpPool : p ∈ pool := by simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hp
  have hp1 : (1 : Real) < p := by exact_mod_cast (hprime p hpPool).one_lt
  unfold iwaniecReciprocalFactorWeight
  exact ⟨inv_nonneg.mpr (Nat.cast_nonneg p), (inv_lt_one_of_one_lt₀ hp1).le⟩

/-- Exact finite main term with both the threshold and the 2r cutoff
masses retained. This is the lower-tree side of the paper's (2.15). -/
theorem iwaniecCubicWeightedMainExpansion_exact {r y : Nat} (hr : 0 < r)
    (pool : Finset Nat) (hprime : ∀ p ∈ pool, Nat.Prime p) :
    iwaniecCubicWeightedMainExpansion r y pool =
      (∏ p ∈ pool, (1 - (p : Real)⁻¹)) -
        iwaniecCubicThresholdMass r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
          (iwaniecDescendingFactors pool) -
        iwaniecCubicTerminalMass r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
          (iwaniecDescendingFactors pool) := by
  unfold iwaniecCubicWeightedMainExpansion
  rw [iwaniecWeightedExpansionSum_eq_tree,
    iwaniecLowerTree_eq_euler_sub_stoppedMass hr _ _ _ (iwaniecReciprocalFactorWeight_bounds pool hprime),
    iwaniecListEulerProduct_descendingFactors, iwaniecWeightedStoppedMass_eq_terminal_add_threshold]
  ring

theorem iwaniecCubicWeightedMainExpansion_paperR {r y : Nat} (hr : 0 < r) (z : Real) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool z) = iwaniecPaperR z -
      iwaniecCubicThresholdMass r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) -
      iwaniecCubicTerminalMass r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) := by
  exact iwaniecCubicWeightedMainExpansion_exact hr _ (fun p hp => (mem_iwaniecStrictPrimePool.mp hp).1)

/-- Only the finite sieve-depth cutoff vanishes here. This is not the
outer history-terminal charge in the Erdős problem. -/
theorem iwaniecCubicWeightedMainExpansion_no_sieve_terminal {r y : Nat} (hr : 0 < r) (z : Real)
    (hcard : (iwaniecStrictPrimePool z).card < 2 * r) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool z) = iwaniecPaperR z -
      iwaniecCubicThresholdMass r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) := by
  have hzero := iwaniecCubicTerminalMass_eq_zero_of_totalDepth r (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight [] (iwaniecDescendingFactors (iwaniecStrictPrimePool z))
    (by simpa [iwaniecDescendingFactors] using hcard)
  rw [iwaniecCubicWeightedMainExpansion_paperR hr z, hzero, sub_zero]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecThresholdFirstPair -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- In the last two available depths the only possible failure is the
finite terminal cut, never a cubic threshold failure. -/
theorem iwaniecCubicThresholdMass_eq_zero_of_last_pair
    {α : Type*} (r : Nat) (restriction : List α → α → Bool) (w : α → Real)
    (selected tail : List α) (hdepth : 2 * r ≤ selected.length + 2) :
    iwaniecCubicThresholdMass r restriction w selected tail = 0 := by
  induction tail generalizing selected with
  | nil => rfl
  | cons p tail ih =>
      rw [iwaniecCubicThresholdMass]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ restriction selected p)
      · rw [dif_pos hselect, ih selected hdepth,
          ih (selected ++ [p]) (by simp only [List.length_append, List.length_singleton]; omega)]
        ring
      · have hterminal : 2 * r ≤ selected.length + 1 := by
          by_contra hn
          have heven : Even selected.length := ⟨r - 1, by omega⟩
          exact hselect ⟨by omega, Or.inl heven⟩
        rw [dif_neg hselect, if_pos hterminal, ih selected hdepth]

/-- Exact first-factor decomposition of the actual stopped threshold tree. -/
theorem iwaniecCubicThresholdMass_eq_sum_firstFactor
    {α : Type*} (r : Nat) (restriction : List α → α → Bool) (w : α → Real)
    (selected tail : List α) :
    iwaniecCubicThresholdMass r restriction w selected tail =
      ∑ i : Fin tail.length,
        if selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected tail[i]) then
          |w tail[i]| * iwaniecCubicThresholdMass r restriction w
            (selected ++ [tail[i]]) (tail.drop (i.val + 1))
        else if 2 * r ≤ selected.length + 1 then 0
        else |w tail[i]| * |iwaniecListEulerProduct w (tail.drop (i.val + 1))| := by
  induction tail with
  | nil => simp [iwaniecCubicThresholdMass]
  | cons p tail ih =>
      rw [iwaniecCubicThresholdMass, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero,
        Fin.val_succ, List.getElem_cons_succ]
      by_cases hs : selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p)
      · simp only [dif_pos hs, if_pos hs]
        exact add_comm _ _
      · simp only [dif_neg hs, if_neg hs]
        by_cases ht : 2 * r ≤ selected.length + 1
        · simp only [if_pos ht, zero_add]
        · simp only [if_neg ht]
          exact add_comm _ _

/-- At depth one with r=2 only the second-prime cubic failure is charged. -/
theorem iwaniecCubicThresholdMass_firstPair_singleton
    (y p : Nat) (tail : List Nat) :
    iwaniecCubicThresholdMass 2 (iwaniecCubicEvenRestriction y)
      iwaniecReciprocalFactorWeight [p] tail =
      ∑ i : Fin tail.length,
        if y ≤ tail[i] ^ 3 * p then
          |iwaniecReciprocalFactorWeight tail[i]| *
            |iwaniecListEulerProduct iwaniecReciprocalFactorWeight (tail.drop (i.val + 1))|
        else 0 := by
  rw [iwaniecCubicThresholdMass_eq_sum_firstFactor]
  apply Finset.sum_congr rfl
  intro i hi
  have hzero := iwaniecCubicThresholdMass_eq_zero_of_last_pair 2
    (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight
    ([p] ++ [tail[i]]) (tail.drop (i.val + 1)) (by simp)
  have hzero' : iwaniecCubicThresholdMass 2 (iwaniecCubicEvenRestriction y)
      iwaniecReciprocalFactorWeight [p, tail[i]] (tail.drop (i.val + 1)) = 0 := hzero
  simp only [List.length_singleton, iwaniecCubicEvenRestriction, List.prod_cons,
    List.prod_nil, mul_one, decide_eq_true_eq]
  by_cases hfail : y ≤ tail[i] ^ 3 * p
  · have hlt : ¬tail[i] ^ 3 * p < y := by omega
    simp only [Fin.getElem_fin] at hfail hlt
    norm_num [hfail, hlt]
  · have hlt : tail[i] ^ 3 * p < y := by omega
    simp only [Fin.getElem_fin] at hfail hlt hzero'
    norm_num [hfail, hlt, hzero']

theorem iwaniecCubicThresholdMass_firstPair_root (y : Nat) (tail : List Nat) :
    iwaniecCubicThresholdMass 2 (iwaniecCubicEvenRestriction y)
      iwaniecReciprocalFactorWeight [] tail =
      ∑ i : Fin tail.length, |iwaniecReciprocalFactorWeight tail[i]| *
        iwaniecCubicThresholdMass 2 (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight [tail[i]] (tail.drop (i.val + 1)) := by
  rw [iwaniecCubicThresholdMass_eq_sum_firstFactor]
  simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2Suffix -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal first even stopped mass: p₂<p₁<z, y/p₁≤p₂³,
with the full omitted Euler product R(p₂). -/
def iwaniecPaperD2At (level z : Real) : Real :=
  ∑ p ∈ iwaniecStrictPrimePool z,
    ∑ q ∈ iwaniecStrictPrimePool (p : Real),
      if level / p ≤ (q : Real) ^ 3 then
        iwaniecPaperR (q : Real) / ((p : Real) * q)
      else 0

def iwaniecPaperD2 (level s : Real) : Real :=
  iwaniecPaperD2At level (Real.exp (Real.log level / s))

theorem iwaniecSum_descendingFactors_real (pool : Finset Nat) (weight : Nat → Real) :
    (∑ i : Fin (iwaniecDescendingFactors pool).length,
      weight (iwaniecDescendingFactors pool)[i]) = ∑ p ∈ pool, weight p := by
  classical
  apply Finset.sum_bij (fun i _hi => (iwaniecDescendingFactors pool)[i])
  · intro i hi
    exact (Finset.mem_sort _).1 (List.getElem_mem i.isLt)
  · intro i hi j hj heq
    apply Fin.ext
    exact (List.getElem_inj (Finset.sort_nodup _ _)).1 heq
  · intro p hp
    have hmem : p ∈ iwaniecDescendingFactors pool := by
      simpa [iwaniecDescendingFactors] using hp
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, heq⟩
  · intro i hi
    rfl

theorem iwaniecCubicThresholdMass_singleton_paperR (y p : Nat) (z : Real) :
    iwaniecCubicThresholdMass 2 (iwaniecCubicEvenRestriction y)
      iwaniecReciprocalFactorWeight [p]
      (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) =
      ∑ q ∈ iwaniecStrictPrimePool z,
        if y ≤ q ^ 3 * p then iwaniecPaperR (q : Real) / q else 0 := by
  classical
  rw [iwaniecCubicThresholdMass_firstPair_singleton]
  calc
    _ = ∑ i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length,
        if y ≤ (iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] ^ 3 * p then
          iwaniecPaperR ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) /
            (iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i]
        else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [iwaniecPaperR_suffix z i]
      rw [abs_of_pos (iwaniecPaperR_pos _)]
      unfold iwaniecReciprocalFactorWeight
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      split <;> simp only [div_eq_mul_inv] <;> ring
    _ = _ := iwaniecSum_descendingFactors_real _
      (fun q => if y ≤ q ^ 3 * p then iwaniecPaperR (q : Real) / q else 0)

theorem iwaniecPaperD2At_nonneg (level z : Real) : 0 ≤ iwaniecPaperD2At level z := by
  classical
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  split
  · exact div_nonneg (iwaniecPaperR_pos _).le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact le_rfl

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecThresholdLayerTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The canonical threshold mass contains precisely the first-failure
layers strictly before the terminal depth 2r. -/
theorem iwaniecCubicThresholdMass_eq_partialLayers {α : Type*} (r : Nat)
    (restriction : List α → α → Bool) (w : α → Real) (selected tail : List α)
    (hselected : selected.length < 2 * r) :
    iwaniecCubicThresholdMass r restriction w selected tail =
      iwaniecThresholdPartialMass restriction w selected tail (2 * r - selected.length - 1) := by
  induction tail generalizing selected with
  | nil => simp [iwaniecCubicThresholdMass]
  | cons p tail ih =>
      by_cases hroom : selected.length + 1 < 2 * r
      · have hcap : 2 * r - selected.length - 1 = (2 * r - selected.length - 2) + 1 := by omega
        have hchild : (selected ++ [p]).length < 2 * r := by simpa using hroom
        have hchildCap : 2 * r - (selected ++ [p]).length - 1 = 2 * r - selected.length - 2 := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [iwaniecCubicThresholdMass, hcap, iwaniecThresholdPartialMass_cons_succ]
        by_cases hc : Even selected.length ∨ restriction selected p
        · rw [dif_pos ⟨hroom, hc⟩, if_pos hc, ih selected hselected, ih (selected ++ [p]) hchild,
            hcap, hchildCap]
        · have hnot : ¬(selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p)) :=
            fun hh => hc hh.2
          rw [dif_neg hnot, if_neg (by omega : ¬2 * r ≤ selected.length + 1), if_neg hc,
            ih selected hselected, hcap]
      · have hterminal : 2 * r ≤ selected.length + 1 := by omega
        have hcap : 2 * r - selected.length - 1 = 0 := by omega
        have hnot : ¬(selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p)) :=
          fun hh => hroom hh.1
        rw [iwaniecCubicThresholdMass, dif_neg hnot, if_pos hterminal, ih selected hselected, hcap]
        simp

theorem iwaniecCubicThresholdMass_root_eq_layers {α : Type*} {r : Nat} (hr : 0 < r)
    (restriction : List α → α → Bool) (w : α → Real) (tail : List α) :
    iwaniecCubicThresholdMass r restriction w [] tail =
      iwaniecThresholdPartialMass restriction w [] tail (2 * r - 1) := by
  simpa only [List.length_nil, Nat.sub_zero] using
    iwaniecCubicThresholdMass_eq_partialLayers r restriction w [] tail (by simp; omega)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSurvivalLayer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The exact surviving depth-k term: every selection, including the
last, passes the rule, and the complete unused suffix is retained. -/
def iwaniecSurvivalLayer {α : Type*} (restriction : List α → α → Bool) (w : α → Real) :
    List α → List α → Nat → Real
  | _, tail, 0 => |iwaniecListEulerProduct w tail|
  | _, [], _ + 1 => 0
  | selected, p :: tail, k + 1 =>
      iwaniecSurvivalLayer restriction w selected tail (k + 1) +
        if Even selected.length ∨ restriction selected p then
          |w p| * iwaniecSurvivalLayer restriction w (selected ++ [p]) tail k
        else 0

@[simp] theorem iwaniecSurvivalLayer_zero {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) :
    iwaniecSurvivalLayer restriction w selected tail 0 = |iwaniecListEulerProduct w tail| := by cases tail <;> rfl

@[simp] theorem iwaniecSurvivalLayer_nil_succ {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected : List α) (k : Nat) :
    iwaniecSurvivalLayer restriction w selected [] (k + 1) = 0 := rfl

theorem iwaniecSurvivalLayer_nonneg {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (k : Nat) :
    0 ≤ iwaniecSurvivalLayer restriction w selected tail k := by
  induction tail generalizing selected k with
  | nil => cases k <;> simp
  | cons p tail ih =>
      cases k with
      | zero => exact abs_nonneg _
      | succ k =>
          rw [iwaniecSurvivalLayer]
          apply add_nonneg (ih selected (k + 1))
          split
          · exact mul_nonneg (abs_nonneg _) (ih (selected ++ [p]) k)
          · exact le_rfl

theorem iwaniecSurvivalLayer_eq_zero_of_length {α : Type*} (restriction : List α → α → Bool)
    (w : α → Real) (selected tail : List α) (k : Nat) (hk : tail.length < k) :
    iwaniecSurvivalLayer restriction w selected tail k = 0 := by
  induction tail generalizing selected k with
  | nil => cases k <;> simp_all
  | cons p tail ih =>
      cases k with
      | zero => omega
      | succ k =>
          have htail : tail.length < k := by simp only [List.length_cons] at hk; omega
          rw [iwaniecSurvivalLayer, ih selected (k + 1) (by omega), ih (selected ++ [p]) k htail]
          simp

theorem iwaniecSurvivalLayer_eq_sum_firstFactor {α : Type*}
    (restriction : List α → α → Bool) (w : α → Real) (selected tail : List α) (k : Nat) :
    iwaniecSurvivalLayer restriction w selected tail (k + 1) =
      ∑ i : Fin tail.length,
        if Even selected.length ∨ restriction selected tail[i] then
          |w tail[i]| * iwaniecSurvivalLayer restriction w (selected ++ [tail[i]]) (tail.drop (i.val + 1)) k
        else 0 := by
  induction tail with
  | nil => simp
  | cons p tail ih =>
      rw [iwaniecSurvivalLayer, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero,
        Fin.val_succ, List.getElem_cons_succ]
      exact add_comm _ _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecTerminalLayerSplit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Split the last finite-depth cut into successful and failed last
selections. Earlier failures do not reach this layer. -/
theorem iwaniecCubicTerminalMass_eq_survival_add_failure {α : Type*} (r : Nat)
    (restriction : List α → α → Bool) (w : α → Real) (selected tail : List α) (k : Nat)
    (hdepth : selected.length + k + 1 = 2 * r) :
    iwaniecCubicTerminalMass r restriction w selected tail =
      iwaniecSurvivalLayer restriction w selected tail (k + 1) +
        iwaniecThresholdLayer restriction w selected tail (k + 1) := by
  induction tail generalizing selected k with
  | nil => simp [iwaniecCubicTerminalMass]
  | cons p tail ih =>
      cases k with
      | zero =>
          have hterminal : 2 * r ≤ selected.length + 1 := by omega
          have hnot : ¬(selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p)) := by omega
          rw [iwaniecCubicTerminalMass, dif_neg hnot, if_pos hterminal,
            iwaniecSurvivalLayer, iwaniecThresholdLayer, ih selected 0 hdepth]
          by_cases hc : Even selected.length ∨ restriction selected p
          · simp only [if_pos hc, iwaniecSurvivalLayer_zero, iwaniecThresholdLayer_zero, mul_zero]
            ring
          · simp only [if_neg hc, if_true]
            ring
      | succ k =>
          have hroom : selected.length + 1 < 2 * r := by omega
          have hchild : (selected ++ [p]).length + k + 1 = 2 * r := by
            simp only [List.length_append, List.length_singleton]
            omega
          by_cases hc : Even selected.length ∨ restriction selected p
          · rw [iwaniecCubicTerminalMass, dif_pos ⟨hroom, hc⟩,
              iwaniecSurvivalLayer, iwaniecThresholdLayer]
            simp only [if_pos hc]
            rw [ih selected (k + 1) hdepth, ih (selected ++ [p]) k hchild]
            ring
          · have hnot : ¬(selected.length + 1 < 2 * r ∧ (Even selected.length ∨ restriction selected p)) :=
              fun hh => hc hh.2
            have hk0 : k + 1 ≠ 0 := by omega
            rw [iwaniecCubicTerminalMass, dif_neg hnot, if_neg (by omega : ¬2 * r ≤ selected.length + 1),
              iwaniecSurvivalLayer, iwaniecThresholdLayer]
            simp only [if_neg hc, if_neg hk0, add_zero]
            exact ih selected (k + 1) hdepth

theorem iwaniecCubicTerminalMass_root_eq_layers {α : Type*} {r : Nat} (hr : 0 < r)
    (restriction : List α → α → Bool) (w : α → Real) (tail : List α) :
    iwaniecCubicTerminalMass r restriction w [] tail =
      iwaniecSurvivalLayer restriction w [] tail (2 * r) +
        iwaniecThresholdLayer restriction w [] tail (2 * r) := by
  have hk : 2 * r - 1 + 1 = 2 * r := by omega
  have hh := iwaniecCubicTerminalMass_eq_survival_add_failure r restriction w [] tail (2 * r - 1)
    (by simp only [List.length_nil, zero_add]; omega)
  simpa only [hk] using hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperMainLayers -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The precise layered form of the paper's (2.15): include failures
through depth 2r and retain only the successful depth-2r terminal mass. -/
theorem iwaniecCubicWeightedMainExpansion_full_layers {r y : Nat} (hr : 0 < r) (z : Real) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool z) = iwaniecPaperR z -
      iwaniecThresholdPartialMass (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (2 * r) -
      iwaniecSurvivalLayer (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (2 * r) := by
  have hk : 2 * r - 1 + 1 = 2 * r := by omega
  have hsum := iwaniecThresholdPartialMass_succ (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight [] (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (2 * r - 1)
  rw [hk] at hsum
  rw [iwaniecCubicWeightedMainExpansion_paperR hr z,
    iwaniecCubicThresholdMass_root_eq_layers hr, iwaniecCubicTerminalMass_root_eq_layers hr, hsum]
  ring

theorem iwaniecCubicWeightedMainExpansion_full_layers_no_tail {r y : Nat} (hr : 0 < r) (z : Real)
    (hcard : (iwaniecStrictPrimePool z).card < 2 * r) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool z) = iwaniecPaperR z -
      iwaniecThresholdPartialMass (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (2 * r) := by
  rw [iwaniecCubicWeightedMainExpansion_full_layers hr z,
    iwaniecSurvivalLayer_eq_zero_of_length _ _ _ _ _ (by simpa [iwaniecDescendingFactors] using hcard), sub_zero]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperStoppedLayer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- A literal stopped layer on the complete strict prime pool. -/
def iwaniecPaperStoppedLayer (offset : Nat) (level z : Real) (k : Nat) : Real :=
  iwaniecCubicRealThresholdLayer offset level (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) k

def iwaniecPaperStoppedPartial (offset : Nat) (level z : Real) (depth : Nat) : Real :=
  iwaniecCubicRealThresholdPartial offset level (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) depth

@[simp] theorem iwaniecPaperStoppedLayer_zero (offset : Nat) (level z : Real) :
    iwaniecPaperStoppedLayer offset level z 0 = 0 := by simp [iwaniecPaperStoppedLayer]

theorem iwaniecPaperStoppedLayer_nonneg (offset : Nat) (level z : Real) (k : Nat) :
    0 ≤ iwaniecPaperStoppedLayer offset level z k := iwaniecCubicRealThresholdLayer_nonneg _ _ _ _

theorem iwaniecPaperStoppedLayer_eq_zero_of_card (offset : Nat) (level z : Real) (k : Nat)
    (hk : (iwaniecStrictPrimePool z).card < k) : iwaniecPaperStoppedLayer offset level z k = 0 := by
  apply iwaniecCubicRealThresholdLayer_eq_zero_of_length
  simpa [iwaniecDescendingFactors] using hk

theorem iwaniecPaperStoppedLayer_add_two (offset : Nat) (level z : Real) (k : Nat) :
    iwaniecPaperStoppedLayer (offset + 2) level z k = iwaniecPaperStoppedLayer offset level z k :=
  iwaniecCubicRealThresholdLayer_add_two _ _ _ _

theorem iwaniecPaperStoppedLayer_parity (offset : Nat) (level z : Real) (k : Nat)
    (hk : ¬Even (offset + k)) : iwaniecPaperStoppedLayer offset level z k = 0 :=
  iwaniecCubicRealThresholdLayer_parity _ _ _ _ hk

/-- Exact first-prime identity. The successful child has the literal
real quotient level/p, and the failed last prime has exactly R(p)/p. -/
theorem iwaniecPaperStoppedLayer_first_prime (offset : Nat) (level z : Real) (k : Nat) :
    iwaniecPaperStoppedLayer offset level z (k + 1) =
      ∑ p ∈ iwaniecStrictPrimePool z,
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecPaperStoppedLayer (offset + 1) (level / p) p k
        else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0 := by
  classical
  change iwaniecCubicRealThresholdLayer offset level
    (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (k + 1) = _
  rw [iwaniecCubicRealThresholdLayer_eq_sum_firstFactor]
  calc
    _ = ∑ i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length,
        if Even offset ∨ ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) ^ 3 < level then
          ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real)⁻¹ *
            iwaniecPaperStoppedLayer (offset + 1)
              (level / (iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i])
              ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) k
        else if k = 0 then ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real)⁻¹ *
          iwaniecPaperR ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [iwaniecPaperR_suffix z i, abs_of_pos (iwaniecPaperR_pos _), iwaniecStrictPrimeSuffix z i] <;> rfl
    _ = _ := iwaniecSum_descendingFactors_real (iwaniecStrictPrimePool z)
      (fun p : Nat => if Even offset ∨ (p : Real) ^ 3 < level then
        (p : Real)⁻¹ * iwaniecPaperStoppedLayer (offset + 1) (level / p) (p : Real) k
      else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0)

/-- Consume the real-level transport in the original finite main term. -/
theorem iwaniecCubicWeightedMainExpansion_stopped_partial {r y : Nat} (hr : 0 < r) (z : Real) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool z) = iwaniecPaperR z -
      iwaniecPaperStoppedPartial 0 y z (2 * r) -
      iwaniecSurvivalLayer (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (2 * r) := by
  have hpositive : ∀ p ∈ iwaniecDescendingFactors (iwaniecStrictPrimePool z), 0 < p := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1.pos
  rw [iwaniecCubicWeightedMainExpansion_full_layers hr z,
    iwaniecThresholdPartialMass_root_eq_realLevel y _ (2 * r) hpositive] <;> rfl

theorem iwaniecCubicWeightedMainExpansion_stopped_partial_no_tail {r y : Nat} (hr : 0 < r) (z : Real)
    (hcard : (iwaniecStrictPrimePool z).card < 2 * r) :
    iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool z) =
      iwaniecPaperR z - iwaniecPaperStoppedPartial 0 y z (2 * r) := by
  rw [iwaniecCubicWeightedMainExpansion_stopped_partial hr z,
    iwaniecSurvivalLayer_eq_zero_of_length _ _ _ _ _ (by simpa [iwaniecDescendingFactors] using hcard), sub_zero]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperStoppedPartial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperStoppedPartial_eq_sum (offset : Nat) (level z : Real) (depth : Nat) :
    iwaniecPaperStoppedPartial offset level z depth =
      ∑ k ∈ Finset.range (depth + 1), iwaniecPaperStoppedLayer offset level z k := rfl

@[simp] theorem iwaniecPaperStoppedPartial_zero (offset : Nat) (level z : Real) :
    iwaniecPaperStoppedPartial offset level z 0 = 0 := by
  rw [iwaniecPaperStoppedPartial_eq_sum]
  simp

theorem iwaniecPaperStoppedPartial_nonneg (offset : Nat) (level z : Real) (depth : Nat) :
    0 ≤ iwaniecPaperStoppedPartial offset level z depth := by
  rw [iwaniecPaperStoppedPartial_eq_sum]
  exact Finset.sum_nonneg (fun k _ => iwaniecPaperStoppedLayer_nonneg offset level z k)

theorem iwaniecPaperStoppedPartial_succ (offset : Nat) (level z : Real) (depth : Nat) :
    iwaniecPaperStoppedPartial offset level z (depth + 1) =
      iwaniecPaperStoppedPartial offset level z depth + iwaniecPaperStoppedLayer offset level z (depth + 1) := by
  rw [iwaniecPaperStoppedPartial_eq_sum, iwaniecPaperStoppedPartial_eq_sum, Finset.sum_range_succ]

/-- Exact cumulative first-prime recursion. The immediate failure term
is explicit; it cannot be hidden in a higher-rank child. -/
theorem iwaniecPaperStoppedPartial_first_prime (offset : Nat) (level z : Real) (depth : Nat) :
    iwaniecPaperStoppedPartial offset level z (depth + 1) =
      ∑ p ∈ iwaniecStrictPrimePool z,
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecPaperStoppedPartial (offset + 1) (level / p) p depth
        else (p : Real)⁻¹ * iwaniecPaperR (p : Real) := by
  classical
  rw [iwaniecPaperStoppedPartial_eq_sum, Finset.sum_range_succ']
  simp only [iwaniecPaperStoppedLayer_zero, add_zero]
  simp_rw [iwaniecPaperStoppedLayer_first_prime]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
  · simp only [if_pos hc, iwaniecPaperStoppedPartial_eq_sum, Finset.mul_sum]
  · simp only [if_neg hc]
    simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma13Natural -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


/-- Integer-endpoint form with the exact coefficient-one source rate.
The fixedValue is uniform over endpoints and all nonnegative increasing
weights on the original interval; no analytic premise remains. -/
theorem exists_iwaniecLemma13_natural_constant :
    ∃ C : Real, 0 < C ∧ ∀ (b : Real → Real) (B A : Nat), 3 ≤ B → B ≤ A →
      MonotoneOn b (Icc (B : Real) (A : Real)) →
      (∀ x ∈ Icc (B : Real) (A : Real), 0 ≤ b x) →
      |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A -
        (∫ x in (B : Real)..(A : Real), b x / (x * Real.log x))| ≤
          C * b A * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  obtain ⟨M, hM, hrem⟩ := exists_iwaniecPrimeReciprocalRemainder_unit_error_all
  let C := iwaniecQuadratureSourceConstant + 2 * M * Real.exp 1
  have hC : 0 < C := by
    have hq := iwaniecQuadratureSourceConstant_pos
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b B A hB hBA hbMono hbNonneg
  let e := M * Real.exp 1 * Real.exp (-Real.sqrt (Real.log (B : Real)))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hBn : (3 : Real) ≤ B := by exact_mod_cast hB
  have hbN : ∀ n ∈ Finset.Icc B A, 0 ≤ b n := by
    intro n hn
    obtain ⟨hnB, hnA⟩ := Finset.mem_Icc.mp hn
    exact hbNonneg n ⟨by exact_mod_cast hnB, by exact_mod_cast hnA⟩
  have hbI : ∀ n ∈ Finset.Ico B A, b n ≤ b (n + 1 : Nat) := by
    intro n hn
    obtain ⟨hnB, hnA⟩ := Finset.mem_Ico.mp hn
    apply hbMono
    · exact ⟨by exact_mod_cast hnB, by exact_mod_cast hnA.le⟩
    · exact ⟨by exact_mod_cast (show B ≤ n + 1 by omega), by exact_mod_cast (show n + 1 ≤ A by omega)⟩
    · exact_mod_cast Nat.le_succ n
  have hremI : ∀ n ∈ Finset.Icc (B - 1) A, |iwaniecPrimeReciprocalRemainder n| ≤ e := by
    intro n hn
    have hnlower := (Finset.mem_Icc.mp hn).1
    have hpred : ((B - 1 : Nat) : Real) = (B : Real) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
    have hny : (B : Real) - 1 ≤ (n : Real) := by rw [← hpred]; exact_mod_cast hnlower
    have hd := iwaniec_unit_decay_le_pred_envelope hBn hny
    have hm := (hrem n).trans (mul_le_mul_of_nonneg_left hd hM.le)
    simpa only [e, mul_assoc] using hm
  have hAbel := abs_iwaniecPrimeReciprocalRemainderAbel_le (fun n => b n) hBA he hbN hbI hremI
  have hQuad := iwaniecWeightedPrimeIntegral_isolated_source_error b hB hBA hbMono hbNonneg
  let W := iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A
  let J := ∫ x in (B : Real)..(A : Real), b x / (x * Real.log x)
  let R := iwaniecPrimeReciprocalRemainderAbel (fun n => b n) B A
  have htri := abs_add_le (W - J - R) R
  rw [sub_add_cancel] at htri
  calc
    _ ≤ |W - J - R| + |R| := htri
    _ ≤ iwaniecQuadratureSourceConstant * b A * Real.exp (-Real.sqrt (Real.log (B : Real))) +
        2 * e * b A := add_le_add hQuad hAbel
    _ = _ := by dsimp [C, e]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecShortWeightedIntegral -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


theorem iwaniecShortWeightedIntegral_bound (b : Real → Real) {B u v M : Real}
    (hB : 2 ≤ B) (hBu : B ≤ u) (huv : u ≤ v)
    (hb : ∀ x ∈ Icc u v, 0 ≤ b x ∧ b x ≤ M) :
    |∫ x in u..v, b x / (x * Real.log x)| ≤ (v - u) * M * iwaniecLogKernel B := by
  have hM : 0 ≤ M := (hb u ⟨le_rfl, huv⟩).1.trans (hb u ⟨le_rfl, huv⟩).2
  have hbound : ∀ x ∈ Set.uIoc u v, ‖b x / (x * Real.log x)‖ ≤ M * iwaniecLogKernel B := by
    intro x hx
    rw [Set.uIoc_of_le huv] at hx
    have hxb : B ≤ x := hBu.trans hx.1.le
    have hxn : 2 ≤ x := hB.trans hxb
    have hbdata := hb x ⟨hx.1.le, hx.2⟩
    have hKpos := (iwaniecLogKernel_pos (by linarith : 1 < x)).le
    have hK := iwaniecLogKernel_antitoneOn_Ici_two hB hxn hxb
    have heq : b x / (x * Real.log x) = b x * iwaniecLogKernel x := by
      unfold iwaniecLogKernel
      ring
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hbdata.1 hKpos)]
    exact mul_le_mul hbdata.2 hK hKpos hM
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hi
  convert hi using 1 <;> ring

theorem iwaniecWeightedIntegral_intervalIntegrable (b : Real → Real) {u v : Real}
    (hu : 1 < u) (huv : u ≤ v) (hb : MonotoneOn b (Icc u v)) :
    IntervalIntegrable (fun x => b x / (x * Real.log x)) volume u v := by
  simpa only [iwaniecLogKernel, one_div, div_eq_mul_inv, one_mul] using
    iwaniecMonotoneWeightedLogKernel_intervalIntegrable b hu huv hb

theorem iwaniecWeightedPrimeInterval_initial_two (b : Nat → Real) {A : Nat} (hA : 2 ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b 2 A =
      (1 / 2 : Real) * b 2 + iwaniecPrimeReciprocalWeightedInterval b 3 A := by
  have hset : (Nat.primesLE A).filter (fun p => 2 ≤ p) =
      insert 2 ((Nat.primesLE A).filter (fun p => 3 ≤ p)) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hpA, hp⟩, hp2⟩
      by_cases heq : p = 2
      · exact Or.inl heq
      · exact Or.inr ⟨⟨hpA, hp⟩, by omega⟩
    · rintro (rfl | ⟨⟨hpA, hp⟩, hp3⟩)
      · exact ⟨⟨hA, Nat.prime_two⟩, le_rfl⟩
      · exact ⟨⟨hpA, hp⟩, by omega⟩
  have hnot : 2 ∉ (Nat.primesLE A).filter (fun p => 3 ≤ p) := by simp
  unfold iwaniecPrimeReciprocalWeightedInterval
  rw [hset, Finset.sum_insert hnot]
  norm_num

end

end Erdos1212Kernel
end
