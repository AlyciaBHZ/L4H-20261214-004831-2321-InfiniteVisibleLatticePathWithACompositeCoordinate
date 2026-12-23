import Erdos1212Kernel.Part010
import Erdos1212Kernel.Part019
import Erdos1212Kernel.Part021
import Erdos1212Kernel.Part022

/- Erdos1212Kernel.IwaniecLemma13Initial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


theorem exists_iwaniecLemma13_initial_constant :
    ∃ C : Real, 0 < C ∧ ∀ (b : Real → Real) (A : Nat), 2 ≤ A →
      MonotoneOn b (Icc 2 (A : Real)) →
      (∀ x ∈ Icc 2 (A : Real), 0 ≤ b x) →
      |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 2 A -
        (∫ x in (2 : Real)..(A : Real), b x / (x * Real.log x))| ≤
          C * b A * Real.exp (-Real.sqrt (Real.log 2)) := by
  obtain ⟨C₀, hC₀, hsource⟩ := exists_iwaniecLemma13_natural_constant
  let D := C₀ + 1 / 2 + iwaniecLogKernel 2
  let C := D * Real.exp (Real.sqrt (Real.log 2))
  have hK : 0 < iwaniecLogKernel 2 := iwaniecLogKernel_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; linarith
  have hC : 0 < C := mul_pos hD (Real.exp_pos _)
  refine ⟨C, hC, ?_⟩
  intro b A hA hbMono hbNonneg
  have hAreal : (2 : Real) ≤ A := by exact_mod_cast hA
  have hbA : 0 ≤ b A := hbNonneg A ⟨hAreal, le_rfl⟩
  have hb2 : 0 ≤ b 2 := hbNonneg 2 ⟨le_rfl, hAreal⟩
  have hb2A : b 2 ≤ b A := hbMono ⟨le_rfl, hAreal⟩ ⟨hAreal, le_rfl⟩ hAreal
  have hCeq : C * b A * Real.exp (-Real.sqrt (Real.log 2)) = D * b A := by
    calc
      _ = D * b A * (Real.exp (Real.sqrt (Real.log 2)) * Real.exp (-Real.sqrt (Real.log 2))) := by
        dsimp [C]
        ring
      _ = D * b A := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hCeq]
  by_cases hA3 : 3 ≤ A
  · have hA3real : (3 : Real) ≤ A := by exact_mod_cast hA3
    have hmono23 : MonotoneOn b (Icc (2 : Real) 3) :=
      hbMono.mono (fun _ hx => ⟨hx.1, hx.2.trans hA3real⟩)
    have hmono3A : MonotoneOn b (Icc (3 : Real) A) :=
      hbMono.mono (fun _ hx => ⟨by linarith [hx.1], hx.2⟩)
    have hnonneg3A : ∀ x ∈ Icc (3 : Real) A, 0 ≤ b x :=
      fun x hx => hbNonneg x ⟨by linarith [hx.1], hx.2⟩
    have hsrc := hsource b 3 A (by omega) hA3 hmono3A hnonneg3A
    have hdecay : Real.exp (-Real.sqrt (Real.log (3 : Real))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hsrc' : |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 3 A -
        (∫ x in (3 : Real)..(A : Real), b x / (x * Real.log x))| ≤ C₀ * b A := by
      have hm := mul_le_mul_of_nonneg_left hdecay (mul_nonneg hC₀.le hbA)
      exact hsrc.trans (by simpa only [mul_one, Nat.cast_ofNat] using hm)
    have hi23 := iwaniecWeightedIntegral_intervalIntegrable b (by norm_num : (1 : Real) < 2)
      (by norm_num : (2 : Real) ≤ 3) hmono23
    have hi3A := iwaniecWeightedIntegral_intervalIntegrable b (by norm_num : (1 : Real) < 3)
      hA3real hmono3A
    have hisplit := intervalIntegral.integral_add_adjacent_intervals hi23 hi3A
    have hshort := iwaniecShortWeightedIntegral_bound b (B := 2) (u := 2) (v := 3) (M := b A)
      (by norm_num) le_rfl (by norm_num) (by
        intro x hx
        have hxA : x ∈ Icc (2 : Real) A := ⟨hx.1, hx.2.trans hA3real⟩
        exact ⟨hbNonneg x hxA, hbMono hxA ⟨hAreal, le_rfl⟩ hxA.2⟩)
    norm_num only [show (3 : Real) - 2 = 1 by norm_num, one_mul] at hshort
    have hsum := iwaniecWeightedPrimeInterval_initial_two (fun n => b n) hA
    have hdecomp : iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 2 A -
        (∫ x in (2 : Real)..(A : Real), b x / (x * Real.log x)) =
        (iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 3 A -
          (∫ x in (3 : Real)..(A : Real), b x / (x * Real.log x))) +
        ((1 / 2 : Real) * b 2 - (∫ x in (2 : Real)..3, b x / (x * Real.log x))) := by
      rw [hsum, ← hisplit]
      norm_num only [Nat.cast_ofNat]
      ring
    rw [hdecomp]
    have hhalf : |(1 / 2 : Real) * b 2| ≤ (1 / 2 : Real) * b A := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hb2A (by norm_num)
    calc
      _ ≤ |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 3 A -
          (∫ x in (3 : Real)..(A : Real), b x / (x * Real.log x))| +
          |(1 / 2 : Real) * b 2 - (∫ x in (2 : Real)..3, b x / (x * Real.log x))| := abs_add_le _ _
      _ ≤ C₀ * b A + ((1 / 2 : Real) * b A + b A * iwaniecLogKernel 2) :=
        add_le_add hsrc' ((abs_sub _ _).trans (add_le_add hhalf hshort))
      _ = _ := by dsimp [D]; ring
  · have hAtwo : A = 2 := by omega
    subst A
    have hzero : iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 3 2 = 0 := by
      unfold iwaniecPrimeReciprocalWeightedInterval
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hp2, hp3⟩ := Finset.mem_filter.mp hp
      have hpupper := (Nat.mem_primesLE.mp hp2).1
      omega
    have hsum : iwaniecPrimeReciprocalWeightedInterval (fun n => b n) 2 2 = (1 / 2 : Real) * b 2 := by
      simpa only [hzero, Nat.cast_ofNat, add_zero] using
        iwaniecWeightedPrimeInterval_initial_two (fun n => b n) (le_refl 2)
    rw [hsum]
    norm_num only [Nat.cast_ofNat, intervalIntegral.integral_same, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hcoeff : (1 / 2 : Real) ≤ D := by dsimp [D]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff hb2

theorem exists_iwaniecLemma13_natural_two_constant :
    ∃ C : Real, 0 < C ∧ ∀ (b : Real → Real) (B A : Nat), 2 ≤ B → B ≤ A →
      MonotoneOn b (Icc (B : Real) (A : Real)) →
      (∀ x ∈ Icc (B : Real) (A : Real), 0 ≤ b x) →
      |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A -
        (∫ x in (B : Real)..(A : Real), b x / (x * Real.log x))| ≤
          C * b A * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  obtain ⟨C₃, hC₃, hthree⟩ := exists_iwaniecLemma13_natural_constant
  obtain ⟨C₂, _hC₂, htwo⟩ := exists_iwaniecLemma13_initial_constant
  refine ⟨max C₃ C₂, hC₃.trans_le (le_max_left _ _), ?_⟩
  intro b B A hB hBA hbMono hbNonneg
  have hbA : 0 ≤ b A := hbNonneg A ⟨by exact_mod_cast hBA, le_rfl⟩
  by_cases hBtwo : B = 2
  · subst B
    have hh := htwo b A hBA hbMono hbNonneg
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₃ C₂) hbA) (Real.exp_pos _).le)
  · have hBthree : 3 ≤ B := by omega
    exact (hthree b B A hBthree hBA hbMono hbNonneg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₃ C₂) hbA)
        (Real.exp_pos _).le)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecRealEndpointBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


def iwaniecRealEndpointConstant : Real := Real.exp 1 / Real.log 2

theorem iwaniecRealEndpointConstant_pos : 0 < iwaniecRealEndpointConstant :=
  div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))

theorem iwaniecLogKernel_source_rate_two {x : Real} (hx : 2 ≤ x) :
    iwaniecLogKernel x ≤ iwaniecRealEndpointConstant * Real.exp (-Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogInv := one_div_le_one_div_of_le hlog2 hlog
  have hxInv := iwaniec_inverse_le_sqrt_log_exponential (show 1 ≤ x by linarith)
  calc
    _ = (1 / x) * (1 / Real.log x) := by unfold iwaniecLogKernel; ring
    _ ≤ (1 / x) * (1 / Real.log 2) := mul_le_mul_of_nonneg_left hlogInv (by positivity)
    _ ≤ (Real.exp 1 * Real.exp (-Real.sqrt (Real.log x))) * (1 / Real.log 2) :=
      mul_le_mul_of_nonneg_right hxInv (by positivity)
    _ = _ := by unfold iwaniecRealEndpointConstant; ring

theorem iwaniecShortWeightedIntegral_source_bound (b : Real → Real) {B u v M : Real}
    (hB : 2 ≤ B) (hBu : B ≤ u) (huv : u ≤ v) (hlen : v - u ≤ 1)
    (hb : ∀ x ∈ Icc u v, 0 ≤ b x ∧ b x ≤ M) :
    |∫ x in u..v, b x / (x * Real.log x)| ≤
      iwaniecRealEndpointConstant * M * Real.exp (-Real.sqrt (Real.log B)) := by
  have hM : 0 ≤ M := (hb u ⟨le_rfl, huv⟩).1.trans (hb u ⟨le_rfl, huv⟩).2
  have hK : 0 ≤ iwaniecLogKernel B := (iwaniecLogKernel_pos (by linarith : 1 < B)).le
  calc
    _ ≤ (v - u) * M * iwaniecLogKernel B := iwaniecShortWeightedIntegral_bound b hB hBu huv hb
    _ ≤ M * iwaniecLogKernel B := by
      have hh := mul_le_mul_of_nonneg_right hlen (mul_nonneg hM hK)
      simpa only [one_mul, mul_assoc] using hh
    _ ≤ M * (iwaniecRealEndpointConstant * Real.exp (-Real.sqrt (Real.log B))) :=
      mul_le_mul_of_nonneg_left (iwaniecLogKernel_source_rate_two hB) hM
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecRealPrimeInterval -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecPrimeReciprocalWeightedRealInterval (b : Real → Real) (B A : Real) : Real :=
  ∑ p ∈ (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => B ≤ (p : Real)), b p / (p : Real)

theorem iwaniec_real_prime_interval_mem {B A : Real} (hA : 0 ≤ A) (p : Nat) :
    p ∈ (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => B ≤ (p : Real)) ↔
      p.Prime ∧ B ≤ (p : Real) ∧ (p : Real) ≤ A := by
  simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff hA]
  tauto

theorem iwaniecWeightedRealInterval_eq_ceil_floor (b : Real → Real) (B A : Real) :
    iwaniecPrimeReciprocalWeightedRealInterval b B A =
      iwaniecPrimeReciprocalWeightedInterval (fun n => b n) (Nat.ceil B) (Nat.floor A) := by
  unfold iwaniecPrimeReciprocalWeightedRealInterval iwaniecPrimeReciprocalWeightedInterval
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Nat.ceil_le]
  · intro p _hp
    ring

theorem iwaniecWeightedRealInterval_eq_zero_of_no_integer (b : Real → Real) {B A : Real}
    (h : Nat.floor A < Nat.ceil B) :
    iwaniecPrimeReciprocalWeightedRealInterval b B A = 0 := by
  rw [iwaniecWeightedRealInterval_eq_ceil_floor]
  unfold iwaniecPrimeReciprocalWeightedInterval
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpA, hpB⟩ := Finset.mem_filter.mp hp
  have hpupper := (Nat.mem_primesLE.mp hpA).1
  omega

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma13Real -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


/-- Literal real-endpoint weighted prime interval with the source's
coefficient-one error, including the initial endpoint B=2. -/
theorem exists_iwaniecLemma13_real_constant :
    ∃ C : Real, 0 < C ∧ ∀ (b : Real → Real) (B A : Real), 2 ≤ B → B ≤ A →
      MonotoneOn b (Icc B A) → (∀ x ∈ Icc B A, 0 ≤ b x) →
      |iwaniecPrimeReciprocalWeightedRealInterval b B A -
        (∫ x in B..A, b x / (x * Real.log x))| ≤
          C * b A * Real.exp (-Real.sqrt (Real.log B)) := by
  obtain ⟨C₀, hC₀, hnatural⟩ := exists_iwaniecLemma13_natural_two_constant
  let K := iwaniecRealEndpointConstant
  let C := C₀ + 2 * K
  have hK : 0 < K := iwaniecRealEndpointConstant_pos
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro b B A hB hBA hbMono hbNonneg
  have hB0 : 0 < B := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hbA : 0 ≤ b A := hbNonneg A ⟨hBA, le_rfl⟩
  let N := Nat.ceil B
  let M := Nat.floor A
  have hBN : B ≤ (N : Real) := Nat.le_ceil B
  have hMA : (M : Real) ≤ A := Nat.floor_le hA0
  have hNshort : (N : Real) < B + 1 := Nat.ceil_lt_add_one hB0.le
  have hMshort : A < (M : Real) + 1 := Nat.lt_floor_add_one A
  have hsubmono {u v : Real} (hBu : B ≤ u) (hvA : v ≤ A) : MonotoneOn b (Icc u v) :=
    hbMono.mono (fun _ hx => ⟨hBu.trans hx.1, hx.2.trans hvA⟩)
  have hsubbound {u v : Real} (hBu : B ≤ u) (hvA : v ≤ A) :
      ∀ x ∈ Icc u v, 0 ≤ b x ∧ b x ≤ b A := by
    intro x hx
    have hxBA : x ∈ Icc B A := ⟨hBu.trans hx.1, hx.2.trans hvA⟩
    exact ⟨hbNonneg x hxBA, hbMono hxBA ⟨hBA, le_rfl⟩ hxBA.2⟩
  by_cases hNM : N ≤ M
  · have hNMreal : (N : Real) ≤ M := by exact_mod_cast hNM
    have hNA : (N : Real) ≤ A := hNMreal.trans hMA
    have hBM : B ≤ (M : Real) := hBN.trans hNMreal
    have hNtwo : 2 ≤ N := by exact_mod_cast hB.trans hBN
    have hnat := hnatural b N M hNtwo hNM (hsubmono hBN hMA)
      (fun x hx => (hsubbound hBN hMA x hx).1)
    have hweight : b M ≤ b A := hbMono ⟨hBM, hMA⟩ ⟨hBA, le_rfl⟩ hMA
    have hdecay : Real.exp (-Real.sqrt (Real.log (N : Real))) ≤ Real.exp (-Real.sqrt (Real.log B)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (Real.sqrt_le_sqrt (Real.log_le_log hB0 hBN))
    have hnat' : |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) N M -
        (∫ x in (N : Real)..(M : Real), b x / (x * Real.log x))| ≤
        C₀ * b A * Real.exp (-Real.sqrt (Real.log B)) := by
      exact hnat.trans (mul_le_mul (mul_le_mul_of_nonneg_left hweight hC₀.le) hdecay
        (Real.exp_pos _).le (mul_nonneg hC₀.le hbA))
    have hleft := iwaniecShortWeightedIntegral_source_bound b hB le_rfl hBN
      (show (N : Real) - B ≤ 1 by linarith) (hsubbound le_rfl hNA)
    have hright := iwaniecShortWeightedIntegral_source_bound b hB hBM hMA
      (show A - (M : Real) ≤ 1 by linarith) (hsubbound hBM le_rfl)
    have hiBN := iwaniecWeightedIntegral_intervalIntegrable b (show 1 < B by linarith)
      hBN (hsubmono le_rfl hNA)
    have hiNM := iwaniecWeightedIntegral_intervalIntegrable b (show 1 < (N : Real) by linarith)
      hNMreal (hsubmono hBN hMA)
    have hiMA := iwaniecWeightedIntegral_intervalIntegrable b (show 1 < (M : Real) by linarith)
      hMA (hsubmono hBM le_rfl)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hiBN hiNM
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hiBN.trans hiNM) hiMA
    have hdecomp : iwaniecPrimeReciprocalWeightedRealInterval b B A -
        (∫ x in B..A, b x / (x * Real.log x)) =
        (iwaniecPrimeReciprocalWeightedInterval (fun n => b n) N M -
          (∫ x in (N : Real)..(M : Real), b x / (x * Real.log x))) -
        (∫ x in B..(N : Real), b x / (x * Real.log x)) -
        (∫ x in (M : Real)..A, b x / (x * Real.log x)) := by
      rw [iwaniecWeightedRealInterval_eq_ceil_floor, ← hsplit2, ← hsplit1]
      ring
    rw [hdecomp]
    have htri := (abs_sub
      (iwaniecPrimeReciprocalWeightedInterval (fun n => b n) N M -
        (∫ x in (N : Real)..(M : Real), b x / (x * Real.log x)) -
        (∫ x in B..(N : Real), b x / (x * Real.log x)))
      (∫ x in (M : Real)..A, b x / (x * Real.log x))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    have herr := htri.trans (add_le_add (add_le_add hnat' hleft) hright)
    convert herr using 1 <;> dsimp [C, K] <;> ring
  · have hMN : M < N := Nat.lt_of_not_ge hNM
    rw [iwaniecWeightedRealInterval_eq_zero_of_no_integer b hMN, zero_sub, abs_neg]
    have hlen : A - B ≤ 1 := by
      have hMNreal : (M : Real) + 1 ≤ N := by exact_mod_cast (show M + 1 ≤ N by omega)
      linarith only [hMshort, hMNreal, hNshort]
    have hshort := iwaniecShortWeightedIntegral_source_bound b hB le_rfl hBA hlen
      (hsubbound le_rfl le_rfl)
    have hKC : K ≤ C := by dsimp [C]; linarith
    exact hshort.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hbA)
      (Real.exp_pos _).le)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAntitoneAbel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The same literal Abel remainder as in Lemma 13, with decreasing
weight variation. The bound is controlled by the lower endpoint b(B). -/
theorem abs_iwaniecPrimeReciprocalRemainderAbel_antitone_le
    (b : Nat → Real) {B A : Nat} {epsilon : Real}
    (hBA : B ≤ A) (hepsilon : 0 ≤ epsilon)
    (hbNonneg : ∀ n ∈ Finset.Icc B A, 0 ≤ b n)
    (hbDecreasing : ∀ n ∈ Finset.Ico B A, b (n + 1) ≤ b n)
    (hrem : ∀ n ∈ Finset.Icc (B - 1) A,
      |iwaniecPrimeReciprocalRemainder n| ≤ epsilon) :
    |iwaniecPrimeReciprocalRemainderAbel b B A| ≤
      2 * epsilon * b B := by
  have hbB : 0 ≤ b B := hbNonneg B (by simp [hBA])
  have hbA : 0 ≤ b A := hbNonneg A (by simp [hBA])
  have hremA : |iwaniecPrimeReciprocalRemainder A| ≤ epsilon := by
    apply hrem A
    simp
    omega
  have hremB : |iwaniecPrimeReciprocalRemainder (B - 1)| ≤ epsilon := by
    apply hrem (B - 1)
    simp
    omega
  have hinner :
      |(∑ n ∈ Finset.Ico B A,
        iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1)))| ≤
        epsilon * (b B - b A) := by
    calc
      |(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1)))| ≤
          ∑ n ∈ Finset.Ico B A,
            |iwaniecPrimeReciprocalRemainder n *
              (b n - b (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico B A,
          epsilon * (b n - b (n + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hbn := hbDecreasing n hn
        have hremn : |iwaniecPrimeReciprocalRemainder n| ≤ epsilon := by
          apply hrem n
          have hnData := Finset.mem_Ico.mp hn
          simp only [Finset.mem_Icc]
          omega
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbn)]
        exact mul_le_mul_of_nonneg_right hremn (sub_nonneg.mpr hbn)
      _ = epsilon * (b B - b A) := by
        rw [← Finset.mul_sum, sum_Ico_forwardDifference b hBA]
  have htermA :
      |iwaniecPrimeReciprocalRemainder A * b A| ≤ epsilon * b A := by
    rw [abs_mul, abs_of_nonneg hbA]
    exact mul_le_mul_of_nonneg_right hremA hbA
  have htermB :
      |iwaniecPrimeReciprocalRemainder (B - 1) * b B| ≤
        epsilon * b B := by
    rw [abs_mul, abs_of_nonneg hbB]
    exact mul_le_mul_of_nonneg_right hremB hbB
  unfold iwaniecPrimeReciprocalRemainderAbel
  calc
    |(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1))) +
        iwaniecPrimeReciprocalRemainder A * b A -
        iwaniecPrimeReciprocalRemainder (B - 1) * b B| ≤
      |(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1))) +
        iwaniecPrimeReciprocalRemainder A * b A| +
        |iwaniecPrimeReciprocalRemainder (B - 1) * b B| :=
      abs_sub _ _
    _ ≤
      (|(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1)))| +
        |iwaniecPrimeReciprocalRemainder A * b A|) +
        |iwaniecPrimeReciprocalRemainder (B - 1) * b B| := by
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤
      (epsilon * (b B - b A) + epsilon * b A) +
        epsilon * b B := by
      exact add_le_add (add_le_add hinner htermA) htermB
    _ = 2 * epsilon * b B := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAntitoneWeightedKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem iwaniecAntitoneWeightedLogKernel_intervalIntegrable (b : Real → Real) {a c : Real}
    (ha : 1 < a) (hac : a ≤ c) (hb : AntitoneOn b (Set.Icc a c)) :
    IntervalIntegrable (fun x => b x * iwaniecLogKernel x) volume a c := by
  have hbi : IntervalIntegrable b volume a c := by
    apply AntitoneOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hac] using hb
  apply hbi.mul_continuousOn
  apply iwaniecLogKernel_continuousOn_Ioi_one.mono
  intro x hx
  rw [Set.uIcc_of_le hac] at hx
  exact ha.trans_le hx.1

theorem iwaniecAntitoneWeightedLogKernel_bounds (b : Real → Real) {a c : Real}
    (ha : 1 < a) (hac : a ≤ c) (hb : AntitoneOn b (Set.Icc a c)) :
    b c * (∫ x in a..c, iwaniecLogKernel x) ≤ iwaniecWeightedLogKernelIntegral b a c ∧
      iwaniecWeightedLogKernelIntegral b a c ≤ b a * (∫ x in a..c, iwaniecLogKernel x) := by
  have hiK := iwaniecLogKernel_intervalIntegrable ha (ha.trans_le hac)
  have hi := iwaniecAntitoneWeightedLogKernel_intervalIntegrable b ha hac hb
  have hlo := intervalIntegral.integral_mono_on hac (hiK.const_mul (b c)) hi (by
    intro x hx
    exact mul_le_mul_of_nonneg_right (hb hx ⟨hac, le_rfl⟩ hx.2) (iwaniecLogKernel_pos (ha.trans_le hx.1)).le)
  have hhi := intervalIntegral.integral_mono_on hac hi (hiK.const_mul (b a)) (by
    intro x hx
    exact mul_le_mul_of_nonneg_right (hb ⟨le_rfl, hac⟩ hx hx.1) (iwaniecLogKernel_pos (ha.trans_le hx.1)).le)
  rw [intervalIntegral.integral_const_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- The decreasing-weight unit defect has the reverse sign. Its cost
is the actual decrement, which will telescope over the original interval. -/
theorem iwaniecAntitoneWeightedLogKernel_unit_error (b : Real → Real) {n : Nat} (hn : 2 ≤ n)
    (hb : AntitoneOn b (Set.Icc (n : Real) ((n + 1 : Nat) : Real))) :
    0 ≤ iwaniecWeightedLogKernelIntegral b n (n + 1 : Nat) -
      b (n + 1 : Nat) * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) ∧
    iwaniecWeightedLogKernelIntegral b n (n + 1 : Nat) -
      b (n + 1 : Nat) * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) ≤
        (b n - b (n + 1 : Nat)) * iwaniecLogKernel n := by
  have hn0 : (1 : Real) < n := by exact_mod_cast (show 1 < n by omega)
  have hnc : (n : Real) ≤ ((n + 1 : Nat) : Real) := by exact_mod_cast Nat.le_succ n
  have h := iwaniecAntitoneWeightedLogKernel_bounds b hn0 hnc hb
  have hw := iwaniecLogLogIncrement_eq_intervalIntegral (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hw
  rw [← hw] at h
  have hdelta : 0 ≤ b n - b (n + 1 : Nat) :=
    sub_nonneg.mpr (hb ⟨le_rfl, hnc⟩ ⟨hnc, le_rfl⟩ hnc)
  have hK := logLogIncrement_le_iwaniecLogKernel_at_pred (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hK
  have hmul := mul_le_mul_of_nonneg_left hK hdelta
  constructor <;> nlinarith [h.1, h.2]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAntitoneQuadrature -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


/-- Exact decreasing-weight quadrature with the original endpoints.
The lower bound retains the telescoping decrement; the initial endpoint
contribution supplies the upper bound. -/
theorem iwaniecWeightedLogLog_antitone_quadrature_bounds (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbAnti : AntitoneOn b (Set.Icc (B : Real) (A : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) (A : Real), 0 ≤ b x) :
    (b A - b B) * iwaniecLogKernel ((B - 1 : Nat) : Real) ≤ iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A ∧
    iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A - iwaniecWeightedLogKernelIntegral b B A ≤
      b B * iwaniecLogKernel ((B - 1 : Nat) : Real) := by
  revert hbAnti hbNonneg
  induction A, hBA using Nat.le_induction with
  | base =>
      intro _hbAnti hbNonneg
      have hb : 0 ≤ b B := hbNonneg B ⟨le_rfl, le_rfl⟩
      have hK := iwaniecLogKernel_pos (x := (B : Real)) (by exact_mod_cast (show 1 < B by omega))
      have hlow := iwaniecLogKernel_at_nat_le_logLogIncrement hB
      have hhigh := logLogIncrement_le_iwaniecLogKernel_at_pred hB
      simp only [iwaniecLogLogIncrementWeightedInterval, Finset.Icc_self, Finset.sum_singleton,
        iwaniecWeightedLogKernelIntegral, intervalIntegral.integral_same, sub_zero, sub_self, zero_mul]
      exact ⟨mul_nonneg hb (hK.le.trans hlow), mul_le_mul_of_nonneg_left hhigh hb⟩
  | succ A hBA ih =>
      intro hbAnti hbNonneg
      have hBAreal : (B : Real) ≤ (A : Real) := by exact_mod_cast hBA
      have hAsucc : (A : Real) ≤ ((A + 1 : Nat) : Real) := by exact_mod_cast Nat.le_succ A
      have hprevSet : Set.Icc (B : Real) A ⊆ Set.Icc (B : Real) (A + 1 : Nat) := by
        intro x hx
        exact ⟨hx.1, hx.2.trans hAsucc⟩
      have hunitSet : Set.Icc (A : Real) (A + 1 : Nat) ⊆ Set.Icc (B : Real) (A + 1 : Nat) := by
        intro x hx
        exact ⟨hBAreal.trans hx.1, hx.2⟩
      have hprev := ih (hbAnti.mono hprevSet) (fun x hx => hbNonneg x (hprevSet hx))
      have hunitMono := hbAnti.mono hunitSet
      have hunit := iwaniecAntitoneWeightedLogKernel_unit_error b (n := A) (by omega) hunitMono
      have hBreal : (1 : Real) < B := by exact_mod_cast (show 1 < B by omega)
      have hAreal : (1 : Real) < A := hBreal.trans_le hBAreal
      have hiPrev := iwaniecAntitoneWeightedLogKernel_intervalIntegrable b hBreal hBAreal (hbAnti.mono hprevSet)
      have hiUnit := iwaniecAntitoneWeightedLogKernel_intervalIntegrable b hAreal hAsucc hunitMono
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
      have hdelta : 0 ≤ b A - b (A + 1 : Nat) :=
        sub_nonneg.mpr (hunitMono ⟨le_rfl, hAsucc⟩ ⟨hAsucc, le_rfl⟩ hAsucc)
      have hLocal := hunit.2.trans (mul_le_mul_of_nonneg_left hK hdelta)
      rw [hId]
      constructor
      · nlinarith only [hprev.1, hLocal]
      · linarith only [hprev.2, hunit.1]

theorem iwaniecWeightedLogLog_antitone_quadrature_error (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hbAnti : AntitoneOn b (Set.Icc (B : Real) (A : Real)))
    (hbNonneg : ∀ x ∈ Set.Icc (B : Real) (A : Real), 0 ≤ b x) :
    |iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A -
      iwaniecWeightedLogKernelIntegral b B A| ≤
        b B * iwaniecLogKernel ((B - 1 : Nat) : Real) := by
  have h := iwaniecWeightedLogLog_antitone_quadrature_bounds b hB hBA hbAnti hbNonneg
  have hbA : 0 ≤ b A := hbNonneg A ⟨by exact_mod_cast hBA, le_rfl⟩
  have hK : 0 ≤ iwaniecLogKernel ((B - 1 : Nat) : Real) :=
    (iwaniecLogKernel_pos (by exact_mod_cast (show 1 < B - 1 by omega))).le
  apply abs_le.mpr
  constructor
  · nlinarith only [h.1, mul_nonneg hbA hK]
  · exact h.2

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAntitonePrimeNatural -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


theorem iwaniecWeightedLogLog_antitone_source_error (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hb : AntitoneOn b (Icc (B : Real) (A : Real)))
    (hb0 : ∀ x ∈ Icc (B : Real) (A : Real), 0 ≤ b x) :
    |iwaniecLogLogIncrementWeightedInterval (fun n => b n) B A -
      iwaniecWeightedLogKernelIntegral b B A| ≤
      iwaniecQuadratureSourceConstant * b B * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  have h := iwaniecWeightedLogLog_antitone_quadrature_error b hB hBA hb hb0
  have hBr : (3 : Real) ≤ B := by exact_mod_cast hB
  have hK := iwaniecLogKernel_pred_source_rate hBr
  have hpred : ((B - 1 : Nat) : Real) = (B : Real) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
  rw [← hpred] at hK
  have hbB : 0 ≤ b B := hb0 B ⟨le_rfl, by exact_mod_cast hBA⟩
  calc
    _ ≤ b B * iwaniecLogKernel ((B - 1 : Nat) : Real) := h
    _ ≤ b B * (iwaniecQuadratureSourceConstant * Real.exp (-Real.sqrt (Real.log (B : Real)))) :=
      mul_le_mul_of_nonneg_left hK hbB
    _ = _ := by ring

theorem iwaniecAntitonePrimeIntegral_isolated_source_error (b : Real → Real) {B A : Nat}
    (hB : 3 ≤ B) (hBA : B ≤ A)
    (hb : AntitoneOn b (Icc (B : Real) (A : Real)))
    (hb0 : ∀ x ∈ Icc (B : Real) (A : Real), 0 ≤ b x) :
    |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A -
      (∫ x in (B : Real)..(A : Real), b x / (x * Real.log x)) -
      iwaniecPrimeReciprocalRemainderAbel (fun n => b n) B A| ≤
      iwaniecQuadratureSourceConstant * b B * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  have h := iwaniecWeightedLogLog_antitone_source_error b hB hBA hb hb0
  have hi : iwaniecWeightedLogKernelIntegral b B A =
      ∫ x in (B : Real)..(A : Real), b x / (x * Real.log x) := by
    unfold iwaniecWeightedLogKernelIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    unfold iwaniecLogKernel
    ring
  rw [hi] at h
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_logLogIncrement_add_remainder (fun n => b n) hBA]
  convert h using 1 <;> congr 1 <;> ring

/-- Uniform decreasing-weight analogue obtained by the source's literal
Abel proof. The effective Mertens premise is discharged, not postulated. -/
theorem exists_iwaniecAntitonePrime_natural_constant :
    ∃ C : Real, 0 < C ∧ ∀ (b : Real → Real) (B A : Nat), 3 ≤ B → B ≤ A →
      AntitoneOn b (Icc (B : Real) (A : Real)) →
      (∀ x ∈ Icc (B : Real) (A : Real), 0 ≤ b x) →
      |iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A -
        (∫ x in (B : Real)..(A : Real), b x / (x * Real.log x))| ≤
          C * b B * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  obtain ⟨M, hM, hrem⟩ := exists_iwaniecPrimeReciprocalRemainder_unit_error_all
  let C := iwaniecQuadratureSourceConstant + 2 * M * Real.exp 1
  have hC : 0 < C := by
    have hq := iwaniecQuadratureSourceConstant_pos
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro b B A hB hBA hbAnti hbNonneg
  let e := M * Real.exp 1 * Real.exp (-Real.sqrt (Real.log (B : Real)))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hBn : (3 : Real) ≤ B := by exact_mod_cast hB
  have hbN : ∀ n ∈ Finset.Icc B A, 0 ≤ b n := by
    intro n hn
    obtain ⟨hnB, hnA⟩ := Finset.mem_Icc.mp hn
    exact hbNonneg n ⟨by exact_mod_cast hnB, by exact_mod_cast hnA⟩
  have hbI : ∀ n ∈ Finset.Ico B A, b (n + 1 : Nat) ≤ b n := by
    intro n hn
    obtain ⟨hnB, hnA⟩ := Finset.mem_Ico.mp hn
    apply hbAnti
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
  have hAbel := abs_iwaniecPrimeReciprocalRemainderAbel_antitone_le (fun n => b n) hBA he hbN hbI hremI
  have hQuad := iwaniecAntitonePrimeIntegral_isolated_source_error b hB hBA hbAnti hbNonneg
  let W := iwaniecPrimeReciprocalWeightedInterval (fun n => b n) B A
  let J := ∫ x in (B : Real)..(A : Real), b x / (x * Real.log x)
  let R := iwaniecPrimeReciprocalRemainderAbel (fun n => b n) B A
  have htri := abs_add_le (W - J - R) R
  rw [sub_add_cancel] at htri
  calc
    _ ≤ |W - J - R| + |R| := htri
    _ ≤ iwaniecQuadratureSourceConstant * b B * Real.exp (-Real.sqrt (Real.log (B : Real))) +
        2 * e * b B := add_le_add hQuad hAbel
    _ = _ := by dsimp [C, e]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma14Integral -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


theorem iwaniec_inv_log_antitoneOn :
    AntitoneOn (fun x : Real => (Real.log x)⁻¹) (Ioi 1) := by
  intro x hx y hy hxy
  exact (inv_le_inv₀ (Real.log_pos hy) (Real.log_pos hx)).mpr
    (Real.log_le_log (zero_lt_one.trans hx) hxy)

theorem iwaniec_inv_log_integral {a b : Real} (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, (Real.log x)⁻¹ / (x * Real.log x)) =
      (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : Real => -(Real.log t)⁻¹)
        ((Real.log x)⁻¹ / (x * Real.log x)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx1 : 1 < x := ha.trans_le hx.1
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx1).ne'
    have hl0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    convert ((Real.hasDerivAt_log hx0).inv hl0).neg using 1 <;>
      field_simp <;> ring
  have hi : IntervalIntegrable (fun x : Real => (Real.log x)⁻¹ / (x * Real.log x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx1 : 1 < x := ha.trans_le hx.1
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx1).ne'
    have hl0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    exact (((Real.continuousAt_log hx0).inv₀ hl0).div
      (continuousAt_id.mul (Real.continuousAt_log hx0)) (mul_ne_zero hx0 hl0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  convert hh using 1 <;> ring

/-- A rounding estimate valid even when the smaller endpoint is 2. -/
theorem iwaniec_log_reciprocal_nearby_two {n x : Real}
    (hn2 : 2 ≤ n) (hn : x - 1 ≤ n) (hnx : n ≤ x) :
    |(Real.log n)⁻¹ - (Real.log x)⁻¹| ≤ 8 / x := by
  by_cases hx3 : 3 ≤ x
  · simpa only [one_div] using
      (iwaniec_log_reciprocal_nearby_bound (c := 1) hx3 hn hnx (by norm_num) le_rfl)
  · have hn0 : 0 < n := by linarith
    have hx0 : 0 < x := hn0.trans_le hnx
    have hln : 0 < Real.log n := Real.log_pos (by linarith)
    have hlogs := Real.log_le_log hn0 hnx
    have hhalf : (1 / 2 : Real) ≤ Real.log n :=
      iwaniec_half_le_log_two.trans (Real.log_le_log (by norm_num) hn2)
    have hninv : (Real.log n)⁻¹ ≤ 2 := by
      have hh : (1 : Real) / Real.log n ≤ 2 := (div_le_iff₀ hln).mpr (by linarith)
      simpa only [one_div] using hh
    have hxinv : 0 ≤ (Real.log x)⁻¹ := inv_nonneg.mpr (hln.le.trans hlogs)
    have hinv : (Real.log x)⁻¹ ≤ (Real.log n)⁻¹ :=
      iwaniec_inv_log_antitoneOn (show 1 < n by linarith) (show 1 < x by linarith) hnx
    rw [abs_of_nonneg (sub_nonneg.mpr hinv)]
    have h8 : 2 ≤ 8 / x := (le_div_iff₀ hx0).mpr (by linarith)
    linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma14Natural -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Set


def iwaniecPrimeLogReciprocalNatInterval (B A : Nat) : Real :=
  ∑ p ∈ (Nat.primesLE A).filter (fun p => B ≤ p), 1 / ((p : Real) * Real.log (p : Real))

theorem iwaniecPrimeLogReciprocalNatInterval_eq_weighted (B A : Nat) :
    iwaniecPrimeLogReciprocalNatInterval B A =
      iwaniecPrimeReciprocalWeightedInterval (fun n => (Real.log (n : Real))⁻¹) B A := by
  unfold iwaniecPrimeLogReciprocalNatInterval iwaniecPrimeReciprocalWeightedInterval
  apply Finset.sum_congr rfl
  intro p hp
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

theorem iwaniecPrimeLogReciprocalNatInterval_eq_zero_of_lt {B A : Nat} (h : A < B) :
    iwaniecPrimeLogReciprocalNatInterval B A = 0 := by
  unfold iwaniecPrimeLogReciprocalNatInterval
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpA, hpB⟩ := Finset.mem_filter.mp hp
  have hpupper := (Nat.mem_primesLE.mp hpA).1
  omega

/-- Literal Lemma 14 at integer endpoints at least 3, proved by the
decreasing-weight Abel argument with the effective Mertens input. -/
theorem exists_iwaniecLemma14_natural_three_constant :
    ∃ C : Real, 0 < C ∧ ∀ B A : Nat, 3 ≤ B → B ≤ A →
      |iwaniecPrimeLogReciprocalNatInterval B A -
        ((Real.log (B : Real))⁻¹ - (Real.log (A : Real))⁻¹)| ≤
          C * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  obtain ⟨C, hC, hsrc⟩ := exists_iwaniecAntitonePrime_natural_constant
  refine ⟨2 * C, by positivity, ?_⟩
  intro B A hB hBA
  have hB1 : (1 : Real) < B := by exact_mod_cast (show 1 < B by omega)
  have hBAreal : (B : Real) ≤ A := by exact_mod_cast hBA
  have hsub : Icc (B : Real) (A : Real) ⊆ Ioi 1 := fun x hx => hB1.trans_le hx.1
  have hanti := iwaniec_inv_log_antitoneOn.mono hsub
  have hnonneg : ∀ x ∈ Icc (B : Real) (A : Real), 0 ≤ (Real.log x)⁻¹ := by
    intro x hx
    exact inv_nonneg.mpr (Real.log_pos (hsub hx)).le
  have hh := hsrc (fun x => (Real.log x)⁻¹) B A hB hBA hanti hnonneg
  rw [iwaniec_inv_log_integral hB1 hBAreal] at hh
  rw [iwaniecPrimeLogReciprocalNatInterval_eq_weighted]
  have hhalf : (1 / 2 : Real) ≤ Real.log (B : Real) :=
    iwaniec_half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ B by omega)))
  have hweight : (Real.log (B : Real))⁻¹ ≤ 2 := by
    have hw : (1 : Real) / Real.log (B : Real) ≤ 2 :=
      (div_le_iff₀ (Real.log_pos hB1)).mpr (by linarith)
    simpa only [one_div] using hw
  calc
    _ ≤ C * (Real.log (B : Real))⁻¹ * Real.exp (-Real.sqrt (Real.log (B : Real))) := hh
    _ ≤ C * 2 * Real.exp (-Real.sqrt (Real.log (B : Real))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hC.le) (Real.exp_pos _).le
    _ = _ := by ring

theorem iwaniecPrimeLogReciprocalNatInterval_initial_two {A : Nat} (hA : 2 ≤ A) :
    iwaniecPrimeLogReciprocalNatInterval 2 A =
      1 / (2 * Real.log 2) + iwaniecPrimeLogReciprocalNatInterval 3 A := by
  rw [iwaniecPrimeLogReciprocalNatInterval_eq_weighted,
    iwaniecPrimeLogReciprocalNatInterval_eq_weighted]
  rw [iwaniecWeightedPrimeInterval_initial_two _ hA]
  norm_num only [Nat.cast_ofNat]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma14Initial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Include the actual prime 2, uniformly in the upper endpoint.
All constants precede both interval endpoints. -/
theorem exists_iwaniecLemma14_natural_two_constant :
    ∃ C : Real, 0 < C ∧ ∀ B A : Nat, 2 ≤ B → B ≤ A →
      |iwaniecPrimeLogReciprocalNatInterval B A -
        ((Real.log (B : Real))⁻¹ - (Real.log (A : Real))⁻¹)| ≤
          C * Real.exp (-Real.sqrt (Real.log (B : Real))) := by
  obtain ⟨C₃, hC₃, hthree⟩ := exists_iwaniecLemma14_natural_three_constant
  let T : Real := 1 / (2 * Real.log 2)
  let D : Real := T - (Real.log 2)⁻¹ + (Real.log 3)⁻¹
  let K : Real := C₃ + |D| + |T| + 1
  let E₂ : Real := Real.exp (-Real.sqrt (Real.log 2))
  let C : Real := max C₃ (K / E₂)
  have hC : 0 < C := hC₃.trans_le (le_max_left _ _)
  have hK : K ≤ C * E₂ := (div_le_iff₀ (Real.exp_pos _)).mp (le_max_right C₃ (K / E₂))
  refine ⟨C, hC, ?_⟩
  intro B A hB hBA
  by_cases hB2 : B = 2
  · subst B
    change |iwaniecPrimeLogReciprocalNatInterval 2 A -
      ((Real.log 2)⁻¹ - (Real.log (A : Real))⁻¹)| ≤ C * E₂
    apply le_trans _ hK
    by_cases hA3 : 3 ≤ A
    · have hh := hthree 3 A (by omega) hA3
      norm_num only [Nat.cast_ofNat] at hh
      have he3 : Real.exp (-Real.sqrt (Real.log (3 : Real))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
      have hsrc : |iwaniecPrimeLogReciprocalNatInterval 3 A -
          ((Real.log 3)⁻¹ - (Real.log (A : Real))⁻¹)| ≤ C₃ :=
        hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he3 hC₃.le)
      have hsplit : iwaniecPrimeLogReciprocalNatInterval 2 A -
          ((Real.log 2)⁻¹ - (Real.log (A : Real))⁻¹) =
          (iwaniecPrimeLogReciprocalNatInterval 3 A -
            ((Real.log 3)⁻¹ - (Real.log (A : Real))⁻¹)) + D := by
        rw [iwaniecPrimeLogReciprocalNatInterval_initial_two hBA]
        dsimp [D, T]
        ring
      rw [hsplit]
      calc
        _ ≤ |iwaniecPrimeLogReciprocalNatInterval 3 A -
            ((Real.log 3)⁻¹ - (Real.log (A : Real))⁻¹)| + |D| := abs_add_le _ _
        _ ≤ C₃ + |D| := add_le_add hsrc le_rfl
        _ ≤ K := by dsimp [K]; linarith [abs_nonneg T]
    · have hA2 : A = 2 := by omega
      subst A
      rw [iwaniecPrimeLogReciprocalNatInterval_initial_two (le_refl 2),
        iwaniecPrimeLogReciprocalNatInterval_eq_zero_of_lt (by omega : 2 < 3)]
      norm_num only [Nat.cast_ofNat, add_zero, sub_self, sub_zero]
      change |T| ≤ K
      dsimp [K]
      linarith [abs_nonneg D]
  · have hB3 : 3 ≤ B := by omega
    exact (hthree B A hB3 hBA).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₃ (K / E₂)) (Real.exp_pos _).le)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma14Real -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPrimeLogReciprocalRealInterval (B A : Real) : Real :=
  ∑ p ∈ (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => B ≤ (p : Real)),
    1 / ((p : Real) * Real.log (p : Real))

theorem iwaniecPrimeLogReciprocalRealInterval_eq_ceil_floor (B A : Real) :
    iwaniecPrimeLogReciprocalRealInterval B A =
      iwaniecPrimeLogReciprocalNatInterval (Nat.ceil B) (Nat.floor A) := by
  unfold iwaniecPrimeLogReciprocalRealInterval iwaniecPrimeLogReciprocalNatInterval
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter, Nat.ceil_le]
  · intro p hp
    rfl

/-- Literal Lemma 14, for every pair of real endpoints a>=b>=2,
with one absolute fixedValue and the exact exp(-sqrt(log b)) rate. -/
theorem exists_iwaniecLemma14_real_constant :
    ∃ C : Real, 0 < C ∧ ∀ B A : Real, 2 ≤ B → B ≤ A →
      |iwaniecPrimeLogReciprocalRealInterval B A -
        ((Real.log B)⁻¹ - (Real.log A)⁻¹)| ≤
          C * Real.exp (-Real.sqrt (Real.log B)) := by
  obtain ⟨C₀, hC₀, hnat⟩ := exists_iwaniecLemma14_natural_two_constant
  let C : Real := C₀ + 16 * Real.exp 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B A hB hBA
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := hB0.trans_le hBA
  let N := Nat.ceil B
  let M := Nat.floor A
  have hBN : B ≤ (N : Real) := Nat.le_ceil B
  have hMA : (M : Real) ≤ A := Nat.floor_le hA0.le
  have hNshort : (N : Real) < B + 1 := Nat.ceil_lt_add_one hB0.le
  have hMshort : A < (M : Real) + 1 := Nat.lt_floor_add_one A
  have hN2 : 2 ≤ N := by exact_mod_cast hB.trans hBN
  have hround : 8 / B ≤ 8 * Real.exp 1 * Real.exp (-Real.sqrt (Real.log B)) := by
    have hh := mul_le_mul_of_nonneg_left
      (iwaniec_inverse_le_sqrt_log_exponential (show 1 ≤ B by linarith)) (by norm_num : (0 : Real) ≤ 8)
    convert hh using 1 <;> ring
  rw [iwaniecPrimeLogReciprocalRealInterval_eq_ceil_floor]
  change |iwaniecPrimeLogReciprocalNatInterval N M -
    ((Real.log B)⁻¹ - (Real.log A)⁻¹)| ≤ C * Real.exp (-Real.sqrt (Real.log B))
  by_cases hNM : N ≤ M
  · have hNMreal : (N : Real) ≤ M := by exact_mod_cast hNM
    have hh := hnat N M hN2 hNM
    have hdecay : Real.exp (-Real.sqrt (Real.log (N : Real))) ≤ Real.exp (-Real.sqrt (Real.log B)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (Real.log_le_log hB0 hBN)))
    have hsrc : |iwaniecPrimeLogReciprocalNatInterval N M -
        ((Real.log (N : Real))⁻¹ - (Real.log (M : Real))⁻¹)| ≤
        C₀ * Real.exp (-Real.sqrt (Real.log B)) :=
      hh.trans (mul_le_mul_of_nonneg_left hdecay hC₀.le)
    have hleft : |(Real.log (N : Real))⁻¹ - (Real.log B)⁻¹| ≤ 8 / B := by
      rw [abs_sub_comm]
      exact (iwaniec_log_reciprocal_nearby_two hB (by linarith) hBN).trans
        (div_le_div_of_nonneg_left (by norm_num) hB0 hBN)
    have hM2 : (2 : Real) ≤ M := hB.trans (hBN.trans hNMreal)
    have hright : |(Real.log (M : Real))⁻¹ - (Real.log A)⁻¹| ≤ 8 / B :=
      (iwaniec_log_reciprocal_nearby_two hM2 (by linarith) hMA).trans
        (div_le_div_of_nonneg_left (by norm_num) hB0 hBA)
    have hsplit : iwaniecPrimeLogReciprocalNatInterval N M -
        ((Real.log B)⁻¹ - (Real.log A)⁻¹) =
        (iwaniecPrimeLogReciprocalNatInterval N M -
          ((Real.log (N : Real))⁻¹ - (Real.log (M : Real))⁻¹)) +
        ((Real.log (N : Real))⁻¹ - (Real.log B)⁻¹) -
        ((Real.log (M : Real))⁻¹ - (Real.log A)⁻¹) := by ring
    rw [hsplit]
    calc
      _ ≤ |(iwaniecPrimeLogReciprocalNatInterval N M -
          ((Real.log (N : Real))⁻¹ - (Real.log (M : Real))⁻¹)) +
          ((Real.log (N : Real))⁻¹ - (Real.log B)⁻¹)| +
          |(Real.log (M : Real))⁻¹ - (Real.log A)⁻¹| := abs_sub _ _
      _ ≤ (|iwaniecPrimeLogReciprocalNatInterval N M -
          ((Real.log (N : Real))⁻¹ - (Real.log (M : Real))⁻¹)| +
          |(Real.log (N : Real))⁻¹ - (Real.log B)⁻¹|) +
          |(Real.log (M : Real))⁻¹ - (Real.log A)⁻¹| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C₀ * Real.exp (-Real.sqrt (Real.log B)) +
          8 * Real.exp 1 * Real.exp (-Real.sqrt (Real.log B))) +
          8 * Real.exp 1 * Real.exp (-Real.sqrt (Real.log B)) :=
        add_le_add (add_le_add hsrc (hleft.trans hround)) (hright.trans hround)
      _ = _ := by dsimp [C]; ring
  · have hMN : M < N := Nat.lt_of_not_ge hNM
    rw [iwaniecPrimeLogReciprocalNatInterval_eq_zero_of_lt hMN, zero_sub, abs_neg]
    have hMNreal : (M : Real) + 1 ≤ N := by exact_mod_cast (show M + 1 ≤ N by omega)
    have hshort : A - 1 ≤ B := by linarith
    have hsmall : |(Real.log B)⁻¹ - (Real.log A)⁻¹| ≤ 8 / B :=
      (iwaniec_log_reciprocal_nearby_two hB hshort hBA).trans
        (div_le_div_of_nonneg_left (by norm_num) hB0 hBA)
    have hcoef : 8 * Real.exp 1 ≤ C := by dsimp [C]; linarith [Real.exp_pos (1 : Real)]
    exact hsmall.trans (hround.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2Exact -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Consumed equality, not a proxy definition: the canonical r=2
threshold tree is exactly the paper's d₂ double-prime sum. -/
theorem iwaniecCubicThresholdMass_eq_paperD2 (y : Nat) (z : Real) :
    iwaniecCubicThresholdMass 2 (iwaniecCubicEvenRestriction y)
      iwaniecReciprocalFactorWeight []
      (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) = iwaniecPaperD2At y z := by
  classical
  rw [iwaniecCubicThresholdMass_firstPair_root]
  calc
    _ = ∑ i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length,
        (((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Nat) : Real)⁻¹ *
          ∑ q ∈ iwaniecStrictPrimePool
              ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real),
            if y ≤ q ^ 3 * (iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] then
              iwaniecPaperR (q : Real) / q else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [iwaniecStrictPrimeSuffix z i, iwaniecCubicThresholdMass_singleton_paperR]
      unfold iwaniecReciprocalFactorWeight
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ = ∑ p ∈ iwaniecStrictPrimePool z, (p : Real)⁻¹ *
        ∑ q ∈ iwaniecStrictPrimePool (p : Real),
          if y ≤ q ^ 3 * p then iwaniecPaperR (q : Real) / q else 0 :=
      iwaniecSum_descendingFactors_real (iwaniecStrictPrimePool z)
        (fun p : Nat => (p : Real)⁻¹ * ∑ q ∈ iwaniecStrictPrimePool (p : Real),
          if y ≤ q ^ 3 * p then iwaniecPaperR (q : Real) / (q : Real) else 0)
    _ = _ := by
      unfold iwaniecPaperD2At
      apply Finset.sum_congr rfl
      intro p hp
      have hp0 : (0 : Real) < p := by exact_mod_cast (mem_iwaniecStrictPrimePool.mp hp).1.pos
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hcond : (y : Real) / p ≤ (q : Real) ^ 3 ↔ y ≤ q ^ 3 * p := by
        rw [div_le_iff₀ hp0]
        exact_mod_cast Iff.rfl
      simp only [hcond]
      split <;> simp only [div_eq_mul_inv, mul_inv_rev, mul_zero] <;> ring

theorem iwaniecCubicWeightedMainExpansion_r_two (y : Nat) (z : Real) :
    iwaniecCubicWeightedMainExpansion 2 y (iwaniecStrictPrimePool z) =
      iwaniecPaperR z - iwaniecPaperD2At y z -
        iwaniecCubicTerminalMass 2 (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight [] (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) := by
  rw [iwaniecCubicWeightedMainExpansion_paperR (by decide : 0 < 2),
    iwaniecCubicThresholdMass_eq_paperD2]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2Support -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Every nonzero pair lies strictly beyond the fourth-root threshold. -/
theorem iwaniecPaperD2_support_quartic {level : Real} {p q : Nat}
    (hp : p.Prime) (hq : q ∈ iwaniecStrictPrimePool (p : Real))
    (hfail : level / p ≤ (q : Real) ^ 3) : level < (p : Real) ^ 4 := by
  have hp0 : (0 : Real) < p := by exact_mod_cast hp.pos
  have hqp := (mem_iwaniecStrictPrimePool.mp hq).2
  have hcube : (q : Real) ^ 3 < (p : Real) ^ 3 :=
    pow_lt_pow_left₀ hqp (Nat.cast_nonneg _) (by norm_num)
  calc
    level ≤ (q : Real) ^ 3 * p := (div_le_iff₀ hp0).mp hfail
    _ < (p : Real) ^ 3 * p := mul_lt_mul_of_pos_right hcube hp0
    _ = (p : Real) ^ 4 := by ring

/-- Remove only terms proved to vanish, retaining the strict prime pool
and every inner second-prime condition. -/
theorem iwaniecPaperD2At_eq_quartic_band (level z : Real) :
    iwaniecPaperD2At level z =
      ∑ p ∈ (iwaniecStrictPrimePool z).filter (fun p : Nat => level < (p : Real) ^ 4),
        ∑ q ∈ iwaniecStrictPrimePool (p : Real),
          if level / p ≤ (q : Real) ^ 3 then
            iwaniecPaperR (q : Real) / ((p : Real) * q) else 0 := by
  classical
  unfold iwaniecPaperD2At
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hb : level < (p : Real) ^ 4
  · rw [if_pos hb]
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro q hq
    have hn : ¬ level / p ≤ (q : Real) ^ 3 := fun hf =>
      hb (iwaniecPaperD2_support_quartic (mem_iwaniecStrictPrimePool.mp hp).1 hq hf)
    rw [if_neg hn]

theorem iwaniecPaperCutoff_prime_quartic_lt {level s : Real}
    (hy : 1 < level) (hs : 4 ≤ s) {p : Nat}
    (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) :
    (p : Real) ^ 4 < level := by
  have hpd := mem_iwaniecStrictPrimePool.mp hp
  have hpow : (p : Real) ^ 4 < Real.exp (Real.log level / s) ^ 4 :=
    pow_lt_pow_left₀ hpd.2 (Nat.cast_nonneg _) (by norm_num)
  apply hpow.trans_le
  calc
    _ = Real.exp (4 * (Real.log level / s)) := (Real.exp_nat_mul _ 4).symm
    _ ≤ Real.exp (Real.log level) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s)]
      nlinarith [Real.log_pos hy]
    _ = level := Real.exp_log (zero_lt_one.trans hy)

theorem iwaniecPaperD2_eq_zero_of_four_le {level s : Real}
    (hy : 1 < level) (hs : 4 ≤ s) : iwaniecPaperD2 level s = 0 := by
  classical
  unfold iwaniecPaperD2
  rw [iwaniecPaperD2At_eq_quartic_band]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hp, hband⟩ := Finset.mem_filter.mp hp
  exact ((not_lt_of_ge (iwaniecPaperCutoff_prime_quartic_lt hy hs hp).le) hband).elim

/-- On the actual d₂ support with s≥2, the last prime is at least y^(1/6)
in logarithmic coordinates. This is the source's exponential-error scale. -/
theorem iwaniecPaperD2_support_log_sixth {level s : Real} {p q : Nat}
    (hy : 1 < level) (hs : 2 ≤ s)
    (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)))
    (hq : q ∈ iwaniecStrictPrimePool (p : Real))
    (hfail : level / p ≤ (q : Real) ^ 3) : Real.log level / 6 ≤ Real.log (q : Real) := by
  have hpPrime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hy0 : 0 < level := zero_lt_one.trans hy
  have hlogp : Real.log (p : Real) < Real.log level / s := by
    have hh := Real.log_lt_log hp0 (mem_iwaniecStrictPrimePool.mp hp).2
    simpa only [Real.log_exp] using hh
  have hhalf : Real.log (p : Real) ≤ Real.log level / 2 :=
    hlogp.le.trans (div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num) hs)
  have hlog := Real.log_le_log (div_pos hy0 hp0) hfail
  rw [Real.log_div hy0.ne' hp0.ne', Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

/-- The proven Euler-product remainder at the literal last prime has
the uniform decay needed in Lemma 16. No new analytic premise is supplied. -/
theorem exists_iwaniecPaperD2_lastPrime_unit_error :
    ∃ C : Real, 0 < C ∧ ∀ (level s : Real) (p q : Nat),
      1 < level → 2 ≤ s →
      p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)) →
      q ∈ iwaniecStrictPrimePool (p : Real) → level / p ≤ (q : Real) ^ 3 →
      |iwaniecPaperR (q : Real) - Real.exp (-Real.eulerMascheroniConstant) / Real.log (q : Real)| ≤
        C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨C, hC, hR⟩ := exists_iwaniecPaperR_unit_error
  refine ⟨C, hC, ?_⟩
  intro level s p q hy hs hp hq hf
  have hq2 : (2 : Real) ≤ q := by exact_mod_cast (mem_iwaniecStrictPrimePool.mp hq).1.two_le
  apply (hR q hq2).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (Real.sqrt_le_sqrt (iwaniecPaperD2_support_log_sixth hy hs hp hq hf))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLemma14Strict -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPrimeLogReciprocalStrictInterval (B A : Real) : Real :=
  ∑ q ∈ (iwaniecStrictPrimePool A).filter (fun q : Nat => B ≤ (q : Real)),
    1 / ((q : Real) * Real.log (q : Real))

/-- The upper prime is removed exactly, not absorbed by changing the
finite prime carrier. -/
theorem iwaniecPrimeLogReciprocalInterval_prime_upper (B : Real) {p : Nat}
    (hp : p.Prime) (hBp : B ≤ (p : Real)) :
    iwaniecPrimeLogReciprocalRealInterval B p =
      iwaniecPrimeLogReciprocalStrictInterval B p + 1 / ((p : Real) * Real.log (p : Real)) := by
  classical
  have hset : (Nat.primesLE p).filter (fun q : Nat => B ≤ (q : Real)) =
      insert p ((iwaniecStrictPrimePool (p : Real)).filter (fun q : Nat => B ≤ (q : Real))) := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, mem_iwaniecStrictPrimePool]
    constructor
    · rintro ⟨⟨hqp, hqPrime⟩, hBq⟩
      by_cases heq : q = p
      · exact Or.inl heq
      · exact Or.inr ⟨⟨hqPrime, by exact_mod_cast (show q < p by omega)⟩, hBq⟩
    · rintro (rfl | ⟨⟨hqPrime, hqp⟩, hBq⟩)
      · exact ⟨⟨le_rfl, hp⟩, hBp⟩
      · exact ⟨⟨by exact_mod_cast hqp.le, hqPrime⟩, hBq⟩
  have hnot : p ∉ (iwaniecStrictPrimePool (p : Real)).filter (fun q : Nat => B ≤ (q : Real)) := by
    intro hh
    have hlt := (mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hh).1).2
    exact (lt_irrefl (p : Real)) hlt
  unfold iwaniecPrimeLogReciprocalRealInterval iwaniecPrimeLogReciprocalStrictInterval
  rw [Nat.floor_natCast, hset, Finset.sum_insert hnot]
  exact add_comm _ _

theorem exists_iwaniecLemma14_strict_prime_upper_constant :
    ∃ C : Real, 0 < C ∧ ∀ (B : Real) (p : Nat), p.Prime → 2 ≤ B → B ≤ (p : Real) →
      |iwaniecPrimeLogReciprocalStrictInterval B p -
        ((Real.log B)⁻¹ - (Real.log (p : Real))⁻¹)| ≤
          C * Real.exp (-Real.sqrt (Real.log B)) := by
  obtain ⟨C₀, hC₀, hclosed⟩ := exists_iwaniecLemma14_real_constant
  refine ⟨C₀ + iwaniecRealEndpointConstant, add_pos hC₀ iwaniecRealEndpointConstant_pos, ?_⟩
  intro B p hp hB hBp
  have hp2 : (2 : Real) ≤ p := hB.trans hBp
  have hK := (iwaniecLogKernel_antitoneOn_Ici_two hB hp2 hBp).trans (iwaniecLogKernel_source_rate_two hB)
  have hK0 : 0 ≤ iwaniecLogKernel (p : Real) := (iwaniecLogKernel_pos (by linarith)).le
  have hsplit : iwaniecPrimeLogReciprocalStrictInterval B p -
      ((Real.log B)⁻¹ - (Real.log (p : Real))⁻¹) =
      (iwaniecPrimeLogReciprocalRealInterval B p -
        ((Real.log B)⁻¹ - (Real.log (p : Real))⁻¹)) - iwaniecLogKernel (p : Real) := by
    rw [iwaniecPrimeLogReciprocalInterval_prime_upper B hp hBp]
    unfold iwaniecLogKernel
    ring
  rw [hsplit]
  calc
    _ ≤ |iwaniecPrimeLogReciprocalRealInterval B p -
        ((Real.log B)⁻¹ - (Real.log (p : Real))⁻¹)| + |iwaniecLogKernel (p : Real)| := abs_sub _ _
    _ ≤ C₀ * Real.exp (-Real.sqrt (Real.log B)) +
        iwaniecRealEndpointConstant * Real.exp (-Real.sqrt (Real.log B)) := by
      rw [abs_of_nonneg hK0]
      exact add_le_add (hclosed B p hB hBp) hK
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2InnerSum -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The inner logarithmic sum in the displayed proof of Lemma 16,
with the original failed cubic condition and strict second-prime cutoff. -/
def iwaniecPaperD2LogInner (level : Real) (p : Nat) : Real :=
  ∑ q ∈ iwaniecStrictPrimePool (p : Real),
    if level / p ≤ (q : Real) ^ 3 then 1 / ((q : Real) * Real.log (q : Real)) else 0

theorem iwaniec_exp_log_third_cube {u : Real} (hu : 0 < u) :
    (Real.exp (Real.log u / 3)) ^ 3 = u := by
  calc
    _ = Real.exp (3 * (Real.log u / 3)) := (Real.exp_nat_mul _ 3).symm
    _ = Real.exp (Real.log u) := by congr 1; ring
    _ = u := Real.exp_log hu

theorem iwaniec_cube_root_band_iff {u : Real} (hu : 0 < u) (q : Nat) :
    u ≤ (q : Real) ^ 3 ↔ Real.exp (Real.log u / 3) ≤ (q : Real) := by
  have hc := iwaniec_exp_log_third_cube hu
  constructor
  · intro h
    by_contra hn
    have hp := pow_lt_pow_left₀ (lt_of_not_ge hn) (Nat.cast_nonneg q : (0 : Real) ≤ q) (by norm_num : (3 : Nat) ≠ 0)
    rw [hc] at hp
    exact (not_lt_of_ge h) hp
  · intro h
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le h 3
    rwa [hc] at hp

theorem iwaniecPaperD2LogInner_eq_strictInterval {level : Real} (p : Nat)
    (hu : 0 < level / p) :
    iwaniecPaperD2LogInner level p =
      iwaniecPrimeLogReciprocalStrictInterval (Real.exp (Real.log (level / p) / 3)) p := by
  classical
  unfold iwaniecPaperD2LogInner iwaniecPrimeLogReciprocalStrictInterval
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [iwaniec_cube_root_band_iff hu q]

/-- Consume Lemma 14 in the actual inner sum of Lemma 16. These are
analytic domain conditions, not a new estimate supplied as a premise. -/
theorem exists_iwaniecPaperD2LogInner_unit_error :
    ∃ C : Real, 0 < C ∧ ∀ (level : Real) (p : Nat), p.Prime →
      8 ≤ level / p → level ≤ (p : Real) ^ 4 →
      |iwaniecPaperD2LogInner level p -
        (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹)| ≤
          C * Real.exp (-Real.sqrt (Real.log (level / p) / 3)) := by
  obtain ⟨C, hC, hstrict⟩ := exists_iwaniecLemma14_strict_prime_upper_constant
  refine ⟨C, hC, ?_⟩
  intro level p hp hu8 hquartic
  have hp0 : (0 : Real) < p := by exact_mod_cast hp.pos
  have hu0 : 0 < level / p := by linarith
  let B := Real.exp (Real.log (level / p) / 3)
  have hcube : B ^ 3 = level / p := iwaniec_exp_log_third_cube hu0
  have hB0 : 0 < B := Real.exp_pos _
  have hB2 : 2 ≤ B := by
    by_contra hn
    have hh := pow_lt_pow_left₀ (lt_of_not_ge hn) hB0.le (by norm_num : (3 : Nat) ≠ 0)
    rw [hcube] at hh
    norm_num only [show (2 : Real) ^ 3 = 8 by norm_num] at hh
    linarith
  have hchild : level / p ≤ (p : Real) ^ 3 := by
    apply (div_le_iff₀ hp0).mpr
    convert hquartic using 1 <;> ring
  have hBp : B ≤ (p : Real) := (iwaniec_cube_root_band_iff hu0 p).mp hchild
  have hh := hstrict B p hp hB2 hBp
  have hlog : Real.log B = Real.log (level / p) / 3 := Real.log_exp _
  have hinv : (Real.log (level / p) / 3)⁻¹ = 3 / Real.log (level / p) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [hlog, hinv] at hh
  rw [iwaniecPaperD2LogInner_eq_strictInterval p hu0]
  exact hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2InnerSourceRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Domain conditions for the inner prime sum are derived from the
original outer prime pool, not added to the final source-bound consumer. -/
theorem iwaniecPaperD2_child_domain {level s : Real} {p : Nat}
    (hy64 : 64 ≤ level) (hs : 2 ≤ s)
    (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) :
    8 ≤ level / p ∧ Real.log level / 6 ≤ Real.log (level / p) / 3 := by
  have hy : 1 < level := by linarith
  have hy0 : 0 < level := zero_lt_one.trans hy
  have hpPrime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hlogp : Real.log (p : Real) < Real.log level / s := by
    have hh := Real.log_lt_log hp0 (mem_iwaniecStrictPrimePool.mp hp).2
    simpa only [Real.log_exp] using hh
  have hhalf : Real.log (p : Real) ≤ Real.log level / 2 :=
    hlogp.le.trans (div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num) hs)
  have hpRoot : (p : Real) ≤ Real.sqrt level := by
    have hh := Real.exp_le_exp.mpr hhalf
    rwa [Real.exp_log hp0, Real.exp_half, Real.exp_log hy0] at hh
  have hroot0 := Real.sqrt_nonneg level
  have hrootSq := Real.sq_sqrt hy0.le
  have hroot8 : 8 ≤ Real.sqrt level := by nlinarith
  constructor
  · apply (le_div_iff₀ hp0).mpr
    have h₁ := mul_le_mul_of_nonneg_right hroot8 hp0.le
    have h₂ := mul_le_mul_of_nonneg_left hpRoot hroot0
    nlinarith only [h₁, h₂, hrootSq]
  · rw [Real.log_div hy0.ne' hp0.ne']
    linarith

/-- The actual logarithmic inner sum, on the already proved quartic
outer band, has exactly the error scale displayed in Lemma 16. -/
theorem exists_iwaniecPaperD2LogInner_source_rate :
    ∃ C : Real, 0 < C ∧ ∀ (level s : Real) (p : Nat),
      64 ≤ level → 2 ≤ s →
      p ∈ (iwaniecStrictPrimePool (Real.exp (Real.log level / s))).filter
        (fun p : Nat => level < (p : Real) ^ 4) →
      |iwaniecPaperD2LogInner level p -
        (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹)| ≤
          C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨C, hC, hinner⟩ := exists_iwaniecPaperD2LogInner_unit_error
  refine ⟨C, hC, ?_⟩
  intro level s p hy hs hp
  obtain ⟨hp, hquartic⟩ := Finset.mem_filter.mp hp
  have hdata := iwaniecPaperD2_child_domain hy hs hp
  have hh := hinner level p (mem_iwaniecStrictPrimePool.mp hp).1 hdata.1 hquartic.le
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (Real.sqrt_le_sqrt hdata.2)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimePowerBandMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral Set


def iwaniecClosedPrimeBand (B A : Real) : Finset Nat :=
  (Nat.primesLE (Nat.floor A)).filter (fun p : Nat => B ≤ (p : Real))

def iwaniecClosedPrimeReciprocalMass (B A : Real) : Real :=
  ∑ p ∈ iwaniecClosedPrimeBand B A, (p : Real)⁻¹

theorem mem_iwaniecClosedPrimeBand {B A : Real} (hA : 0 ≤ A) (p : Nat) :
    p ∈ iwaniecClosedPrimeBand B A ↔ p.Prime ∧ B ≤ (p : Real) ∧ (p : Real) ≤ A :=
  iwaniec_real_prime_interval_mem hA p

theorem iwaniecClosedPrimeReciprocalMass_eq_weighted (B A : Real) :
    iwaniecClosedPrimeReciprocalMass B A =
      iwaniecPrimeReciprocalWeightedRealInterval (fun _ => 1) B A := by
  unfold iwaniecClosedPrimeReciprocalMass iwaniecClosedPrimeBand iwaniecPrimeReciprocalWeightedRealInterval
  simp only [one_div]

theorem iwaniec_log_kernel_integral {a b : Real} (ha : 1 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / (x * Real.log x)) = Real.log (Real.log b) - Real.log (Real.log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hab] at hx
    have hx1 : 1 < x := ha.trans_le hx.1
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx1).ne'
    have hl0 : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    convert (Real.hasDerivAt_log hx0).log hl0 using 1 <;> field_simp <;> ring
  · exact iwaniecLogKernel_intervalIntegrable ha (ha.trans_le hab)

/-- Uniform reciprocal mass on the exact power interval containing
both primes of every nonzero d2 pair. The finite comparison into this
interval is supplied separately before it is consumed. -/
theorem exists_iwaniecPrimePowerBand_mass_bound :
    ∃ K : Real, 0 < K ∧ ∀ L : Real, 6 * Real.log 2 ≤ L →
      iwaniecClosedPrimeReciprocalMass (Real.exp (L / 6)) (Real.exp (L / 2)) ≤ K := by
  obtain ⟨C, hC, hsrc⟩ := exists_iwaniecLemma13_real_constant
  refine ⟨C + Real.log 3, add_pos hC (Real.log_pos (by norm_num)), ?_⟩
  intro L hL
  have hL0 : 0 < L := by have hh := Real.log_pos (show (1 : Real) < 2 by norm_num); linarith
  have hB : 2 ≤ Real.exp (L / 6) := by
    calc
      (2 : Real) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L / 6) := Real.exp_le_exp.mpr (by linarith)
  have hBA : Real.exp (L / 6) ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
  have hh := hsrc (fun _ => 1) (Real.exp (L / 6)) (Real.exp (L / 2)) hB hBA
    (fun _ _ _ _ _ => le_rfl) (fun _ _ => by norm_num)
  have hmain : (∫ x in (Real.exp (L / 6))..(Real.exp (L / 2)), 1 / (x * Real.log x)) = Real.log 3 := by
    rw [iwaniec_log_kernel_integral (by linarith) hBA, Real.log_exp, Real.log_exp]
    rw [← Real.log_div (by positivity : L / 2 ≠ 0) (by positivity : L / 6 ≠ 0)]
    congr 1
    field_simp [hL0.ne']
    <;> ring
  rw [hmain, mul_one] at hh
  have he : Real.exp (-Real.sqrt (Real.log (Real.exp (L / 6)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hbound := hh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC.le)
  rw [← iwaniecClosedPrimeReciprocalMass_eq_weighted] at hbound
  have hu := (le_abs_self (iwaniecClosedPrimeReciprocalMass (Real.exp (L / 6)) (Real.exp (L / 2)) - Real.log 3)).trans hbound
  linarith

theorem iwaniec_log_level_sixtyfour {level : Real} (hy : 64 ≤ level) :
    6 * Real.log 2 ≤ Real.log level := by
  have hh := Real.log_le_log (by norm_num : (0 : Real) < 64) hy
  rw [show (64 : Real) = 2 ^ 6 by norm_num, Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2MassCarrier -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPaperD2OuterBand (level s : Real) : Finset Nat :=
  (iwaniecStrictPrimePool (Real.exp (Real.log level / s))).filter
    (fun p : Nat => level < (p : Real) ^ 4)

def iwaniecPaperD2InnerPool (level : Real) (p : Nat) : Finset Nat :=
  (iwaniecStrictPrimePool (p : Real)).filter (fun q : Nat => level / p ≤ (q : Real) ^ 3)

def iwaniecPaperD2ControlBand (level : Real) : Finset Nat :=
  iwaniecClosedPrimeBand (Real.exp (Real.log level / 6)) (Real.exp (Real.log level / 2))

theorem iwaniecPaperD2_prime_upper {level s : Real} (hy : 1 < level) (hs : 2 ≤ s)
    {p : Nat} (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) :
    (p : Real) ≤ Real.exp (Real.log level / 2) := by
  apply (mem_iwaniecStrictPrimePool.mp hp).2.le.trans
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num) hs

theorem iwaniecPaperD2_outer_subset_control {level s : Real} (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperD2OuterBand level s ⊆ iwaniecPaperD2ControlBand level := by
  intro p hp
  obtain ⟨hp, hquartic⟩ := Finset.mem_filter.mp hp
  have hpPrime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hl := Real.log_lt_log (zero_lt_one.trans hy) hquartic
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hL := Real.log_pos hy
  have hlog : Real.log level / 6 ≤ Real.log (p : Real) := by linarith
  have hlower : Real.exp (Real.log level / 6) ≤ (p : Real) := by
    have hh := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hp0] at hh
  exact (mem_iwaniecClosedPrimeBand (Real.exp_pos _).le p).mpr
    ⟨hpPrime, hlower, iwaniecPaperD2_prime_upper hy hs hp⟩

theorem iwaniecPaperD2_inner_subset_control {level s : Real} (hy : 1 < level) (hs : 2 ≤ s)
    {p : Nat} (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) :
    iwaniecPaperD2InnerPool level p ⊆ iwaniecPaperD2ControlBand level := by
  intro q hq
  obtain ⟨hq, hfail⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqPrime, hqp⟩ := mem_iwaniecStrictPrimePool.mp hq
  have hq0 : (0 : Real) < q := by exact_mod_cast hqPrime.pos
  have hl := iwaniecPaperD2_support_log_sixth hy hs hp hq hfail
  have hlower : Real.exp (Real.log level / 6) ≤ (q : Real) := by
    have hh := Real.exp_le_exp.mpr hl
    rwa [Real.exp_log hq0] at hh
  exact (mem_iwaniecClosedPrimeBand (Real.exp_pos _).le q).mpr
    ⟨hqPrime, hlower, hqp.le.trans (iwaniecPaperD2_prime_upper hy hs hp)⟩

/-- Exact filtered-pool form of the canonical double sum. Both the
quartic outer band and the failed cubic inner condition are retained. -/
theorem iwaniecPaperD2_eq_mass_carrier (level s : Real) :
    iwaniecPaperD2 level s = ∑ p ∈ iwaniecPaperD2OuterBand level s,
      ∑ q ∈ iwaniecPaperD2InnerPool level p, iwaniecPaperR (q : Real) / ((p : Real) * q) := by
  classical
  unfold iwaniecPaperD2
  rw [iwaniecPaperD2At_eq_quartic_band]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [iwaniecPaperD2InnerPool, Finset.sum_filter]

theorem iwaniecPaperD2LogInner_eq_pool (level : Real) (p : Nat) :
    iwaniecPaperD2LogInner level p =
      ∑ q ∈ iwaniecPaperD2InnerPool level p, 1 / ((q : Real) * Real.log (q : Real)) := by
  classical
  simp only [iwaniecPaperD2LogInner, iwaniecPaperD2InnerPool, Finset.sum_filter]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2ReciprocalMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPaperD2PairMass (level s : Real) : Real :=
  ∑ p ∈ iwaniecPaperD2OuterBand level s,
    ∑ q ∈ iwaniecPaperD2InnerPool level p, 1 / ((p : Real) * q)

theorem iwaniecPaperD2PairMass_nonneg (level s : Real) : 0 ≤ iwaniecPaperD2PairMass level s := by
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  positivity

theorem iwaniecPaperD2PairMass_eq_iterated (level s : Real) :
    iwaniecPaperD2PairMass level s = ∑ p ∈ iwaniecPaperD2OuterBand level s,
      (p : Real)⁻¹ * ∑ q ∈ iwaniecPaperD2InnerPool level p, (q : Real)⁻¹ := by
  unfold iwaniecPaperD2PairMass
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- Both bounds concern the actual source pools. Their inclusion in
the power interval has been proved before applying the analytic bound. -/
theorem exists_iwaniecPaperD2_reciprocal_mass_bounds :
    ∃ K : Real, 0 < K ∧ ∀ level s : Real, 64 ≤ level → 2 ≤ s →
      (∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹) ≤ K ∧
      ∀ p ∈ iwaniecPaperD2OuterBand level s,
        (∑ q ∈ iwaniecPaperD2InnerPool level p, (q : Real)⁻¹) ≤ K := by
  obtain ⟨K, hK, hband⟩ := exists_iwaniecPrimePowerBand_mass_bound
  refine ⟨K, hK, ?_⟩
  intro level s hy hs
  have hy1 : 1 < level := by linarith
  have hcontrol := hband (Real.log level) (iwaniec_log_level_sixtyfour hy)
  change (∑ p ∈ iwaniecPaperD2ControlBand level, (p : Real)⁻¹) ≤ K at hcontrol
  constructor
  · have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Nat => (p : Real)⁻¹)
      (iwaniecPaperD2_outer_subset_control hy1 hs)
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
    exact hh.trans hcontrol
  · intro p hp
    have hpPool := (Finset.mem_filter.mp hp).1
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : Nat => (q : Real)⁻¹)
      (iwaniecPaperD2_inner_subset_control hy1 hs hpPool)
      (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
    exact hh.trans hcontrol

theorem exists_iwaniecPaperD2_pair_mass_bound :
    ∃ K : Real, 0 < K ∧ ∀ level s : Real, 64 ≤ level → 2 ≤ s →
      (∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹) ≤ K ∧
      iwaniecPaperD2PairMass level s ≤ K ^ 2 := by
  obtain ⟨K, hK, hmass⟩ := exists_iwaniecPaperD2_reciprocal_mass_bounds
  refine ⟨K, hK, ?_⟩
  intro level s hy hs
  obtain ⟨hout, hin⟩ := hmass level s hy hs
  refine ⟨hout, ?_⟩
  rw [iwaniecPaperD2PairMass_eq_iterated]
  calc
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹ * K := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hin p hp) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ K * K := mul_le_mul_of_nonneg_right hout hK.le
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2RemainderIdentity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The logarithmic double sum after replacing R(q) by exp(-gamma)/log(q),
with exactly the original outer band and inner failed cubic condition. -/
def iwaniecPaperD2LogSum (level s : Real) : Real :=
  ∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹ * iwaniecPaperD2LogInner level p

/-- The literal remaining outer sum in the proof of Lemma 16. -/
def iwaniecPaperD2OuterMain (level s : Real) : Real :=
  ∑ p ∈ iwaniecPaperD2OuterBand level s,
    (p : Real)⁻¹ * (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹)

theorem iwaniecPaperD2LogSum_eq_double_sum (level s : Real) :
    iwaniecPaperD2LogSum level s = ∑ p ∈ iwaniecPaperD2OuterBand level s,
      ∑ q ∈ iwaniecPaperD2InnerPool level p, 1 / ((p : Real) * q * Real.log (q : Real)) := by
  unfold iwaniecPaperD2LogSum
  apply Finset.sum_congr rfl
  intro p hp
  rw [iwaniecPaperD2LogInner_eq_pool, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- Exact normalization of the total R-replacement error; no weight
or omitted prime suffix is lost before the triangle inequality. -/
theorem iwaniecPaperD2_log_remainder_identity (level s c : Real) :
    iwaniecPaperD2 level s - c * iwaniecPaperD2LogSum level s =
      ∑ p ∈ iwaniecPaperD2OuterBand level s,
        ∑ q ∈ iwaniecPaperD2InnerPool level p,
          (iwaniecPaperR (q : Real) - c / Real.log (q : Real)) / ((p : Real) * q) := by
  rw [iwaniecPaperD2_eq_mass_carrier, iwaniecPaperD2LogSum_eq_double_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem iwaniecPaperD2_outer_remainder_identity (level s : Real) :
    iwaniecPaperD2LogSum level s - iwaniecPaperD2OuterMain level s =
      ∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹ *
        (iwaniecPaperD2LogInner level p -
          (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹)) := by
  unfold iwaniecPaperD2LogSum iwaniecPaperD2OuterMain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2EulerError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The actual total error from replacing the last-prime Euler product.
The double reciprocal mass is uniformly bounded by a proved producer. -/
theorem exists_iwaniecPaperD2_Euler_replacement_error :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 64 ≤ level → 2 ≤ s →
      |iwaniecPaperD2 level s - Real.exp (-Real.eulerMascheroniConstant) * iwaniecPaperD2LogSum level s| ≤
        C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨A, hA, hR⟩ := exists_iwaniecPaperD2_lastPrime_unit_error
  obtain ⟨K, hK, hmass⟩ := exists_iwaniecPaperD2_pair_mass_bound
  refine ⟨A * K ^ 2, by positivity, ?_⟩
  intro level s hy hs
  let E := Real.exp (-Real.sqrt (Real.log level / 6))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have htotal := (hmass level s hy hs).2
  rw [iwaniecPaperD2_log_remainder_identity]
  calc
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s,
        |∑ q ∈ iwaniecPaperD2InnerPool level p,
          (iwaniecPaperR (q : Real) - Real.exp (-Real.eulerMascheroniConstant) / Real.log (q : Real)) /
            ((p : Real) * q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s,
        ∑ q ∈ iwaniecPaperD2InnerPool level p,
          |(iwaniecPaperR (q : Real) - Real.exp (-Real.eulerMascheroniConstant) / Real.log (q : Real)) /
            ((p : Real) * q)| := by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s,
        ∑ q ∈ iwaniecPaperD2InnerPool level p, A * E * (1 / ((p : Real) * q)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpPool := (Finset.mem_filter.mp hp).1
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqPool, hf⟩ := Finset.mem_filter.mp hq
      have hh := hR level s p q (by linarith) hs hpPool hqPool hf
      have hden : 0 ≤ (p : Real) * q := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [abs_div, abs_of_nonneg hden]
      calc
        _ ≤ A * E / ((p : Real) * q) := div_le_div_of_nonneg_right hh hden
        _ = _ := by ring
    _ = A * E * iwaniecPaperD2PairMass level s := by
      unfold iwaniecPaperD2PairMass
      simp only [Finset.mul_sum]
    _ ≤ A * E * K ^ 2 := mul_le_mul_of_nonneg_left htotal (mul_nonneg hA.le he)
    _ = _ := by dsimp [E]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2SummedError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_iwaniecPaperD2_summed_inner_error :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 64 ≤ level → 2 ≤ s →
      |iwaniecPaperD2LogSum level s - iwaniecPaperD2OuterMain level s| ≤
        C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨A, hA, hinner⟩ := exists_iwaniecPaperD2LogInner_source_rate
  obtain ⟨K, hK, hmass⟩ := exists_iwaniecPaperD2_pair_mass_bound
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro level s hy hs
  let E := Real.exp (-Real.sqrt (Real.log level / 6))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have hout := (hmass level s hy hs).1
  rw [iwaniecPaperD2_outer_remainder_identity]
  calc
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s,
        |(p : Real)⁻¹ * (iwaniecPaperD2LogInner level p -
          (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹ * (A * E) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
      exact mul_le_mul_of_nonneg_left (hinner level s p hy hs hp) (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = A * E * (∑ p ∈ iwaniecPaperD2OuterBand level s, (p : Real)⁻¹) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ A * E * K := mul_le_mul_of_nonneg_left hout (mul_nonneg hA.le he)
    _ = _ := by dsimp [E]; ring

/-- Both actual errors have now been summed. The remaining main term
is the literal outer prime sum, with the paper's exp(gamma) normalization. -/
theorem exists_iwaniecPaperD2_outer_main_error :
    ∃ C : Real, 0 < C ∧ ∀ level s : Real, 64 ≤ level → 2 ≤ s →
      |Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s -
        iwaniecPaperD2OuterMain level s| ≤ C * Real.exp (-Real.sqrt (Real.log level / 6)) := by
  obtain ⟨A, hA, hR⟩ := exists_iwaniecPaperD2_Euler_replacement_error
  obtain ⟨B, hB, hinner⟩ := exists_iwaniecPaperD2_summed_inner_error
  refine ⟨Real.exp Real.eulerMascheroniConstant * A + B, by positivity, ?_⟩
  intro level s hy hs
  have hgamma : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsplit : Real.exp Real.eulerMascheroniConstant * iwaniecPaperD2 level s -
      iwaniecPaperD2OuterMain level s =
      Real.exp Real.eulerMascheroniConstant *
        (iwaniecPaperD2 level s - Real.exp (-Real.eulerMascheroniConstant) * iwaniecPaperD2LogSum level s) +
        (iwaniecPaperD2LogSum level s - iwaniecPaperD2OuterMain level s) := by
    rw [mul_sub, ← mul_assoc, hgamma, one_mul]
    ring
  rw [hsplit]
  calc
    _ ≤ |Real.exp Real.eulerMascheroniConstant *
        (iwaniecPaperD2 level s - Real.exp (-Real.eulerMascheroniConstant) * iwaniecPaperD2LogSum level s)| +
        |iwaniecPaperD2LogSum level s - iwaniecPaperD2OuterMain level s| := abs_add_le _ _
    _ ≤ Real.exp Real.eulerMascheroniConstant * (A * Real.exp (-Real.sqrt (Real.log level / 6))) +
        B * Real.exp (-Real.sqrt (Real.log level / 6)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hR level s hy hs) (Real.exp_pos _).le)
        (hinner level s hy hs)
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperD2OuterBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPaperD2ClosedOuterBand (level s : Real) : Finset Nat :=
  iwaniecClosedPrimeBand (Real.exp (Real.log level / 4)) (Real.exp (Real.log level / s))

def iwaniecPaperD2ClosedOuterMain (level s : Real) : Real :=
  ∑ p ∈ iwaniecPaperD2ClosedOuterBand level s,
    (p : Real)⁻¹ * (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹)

def iwaniecPaperD2OuterBoundary (level s : Real) : Real :=
  ∑ p ∈ iwaniecPaperD2ClosedOuterBand level s \ iwaniecPaperD2OuterBand level s,
    (p : Real)⁻¹ * (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹)

theorem iwaniecPaperD2_outer_subset_closed {level : Real} (hy : 1 < level) (s : Real) :
    iwaniecPaperD2OuterBand level s ⊆ iwaniecPaperD2ClosedOuterBand level s := by
  intro p hp
  obtain ⟨hp, hquartic⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpPrime, hpUpper⟩ := mem_iwaniecStrictPrimePool.mp hp
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hl := Real.log_lt_log (zero_lt_one.trans hy) hquartic
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hlog : Real.log level / 4 ≤ Real.log (p : Real) := by linarith
  have hlower := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hp0] at hlower
  exact (mem_iwaniecClosedPrimeBand (Real.exp_pos _).le p).mpr ⟨hpPrime, hlower, hpUpper.le⟩

theorem iwaniecPaperD2_closed_weight_nonneg {level s : Real} (hy : 1 < level) (hs : 2 ≤ s)
    {p : Nat} (hp : p ∈ iwaniecPaperD2ClosedOuterBand level s) :
    0 ≤ (p : Real)⁻¹ * (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹) := by
  obtain ⟨hpPrime, hpLower, hpUpper⟩ := (mem_iwaniecClosedPrimeBand (Real.exp_pos _).le p).mp hp
  have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hp1 : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
  have hlp := Real.log_pos hp1
  have hL := Real.log_pos hy
  have hlo := Real.log_le_log (Real.exp_pos _) hpLower
  have hhi := Real.log_le_log hp0 hpUpper
  rw [Real.log_exp] at hlo hhi
  have hhalf : Real.log (p : Real) ≤ Real.log level / 2 :=
    hhi.trans (div_le_div_of_nonneg_left hL.le (by norm_num) hs)
  have hlogid : Real.log (level / p) = Real.log level - Real.log (p : Real) :=
    Real.log_div (zero_lt_one.trans hy).ne' hp0.ne'
  have hchild : 0 < Real.log (level / p) := by rw [hlogid]; linarith
  have hbracket : (Real.log (p : Real))⁻¹ ≤ 3 / Real.log (level / p) := by
    have hh : 1 / Real.log (p : Real) ≤ 3 / Real.log (level / p) := by
      apply (div_le_div_iff₀ hlp hchild).mpr
      rw [hlogid]
      linarith
    simpa only [one_div] using hh
  exact mul_nonneg (inv_nonneg.mpr hp0.le) (sub_nonneg.mpr hbracket)

/-- Exact finite endpoint transport. The omitted endpoint terms are
retained as a boundary sum before any inequality is taken. -/
theorem iwaniecPaperD2_outer_boundary_identity {level : Real} (hy : 1 < level) (s : Real) :
    iwaniecPaperD2OuterMain level s =
      iwaniecPaperD2ClosedOuterMain level s - iwaniecPaperD2OuterBoundary level s := by
  have hh := Finset.sum_sdiff
    (f := fun p : Nat => (p : Real)⁻¹ * (3 / Real.log (level / p) - (Real.log (p : Real))⁻¹))
    (iwaniecPaperD2_outer_subset_closed hy s)
  change iwaniecPaperD2OuterBoundary level s + iwaniecPaperD2OuterMain level s =
    iwaniecPaperD2ClosedOuterMain level s at hh
  linarith

theorem iwaniecPaperD2_outer_main_le_closed {level s : Real} (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperD2OuterMain level s ≤ iwaniecPaperD2ClosedOuterMain level s := by
  have hboundary : 0 ≤ iwaniecPaperD2OuterBoundary level s := by
    apply Finset.sum_nonneg
    intro p hp
    exact iwaniecPaperD2_closed_weight_nonneg hy hs (Finset.mem_sdiff.mp hp).1
  rw [iwaniecPaperD2_outer_boundary_identity hy s]
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveSeriesMonotonicity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecOddSieveSeries_antitoneOn_Ici_three :
    AntitoneOn iwaniecOddSieveSeries (Set.Ici (3 : Real)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (3 : Real))
    (iwaniecOddSieveSeries_continuousOn.mono
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  · intro s hs
    rw [interior_Ici] at hs
    exact (iwaniecOddSieveSeries_hasDerivAt hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    change (3 : Real) < s at hs
    rw [iwaniecOddSieveSeries_deriv_eq hs]
    have hden : 0 ≤ s - 1 := by linarith
    have heven : 0 ≤ iwaniecEvenSieveSeries (s - 1) :=
      iwaniecEvenSieveSeries_nonneg (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr heven) hden

theorem iwaniecOddSieveSeries_antitoneOn :
    AntitoneOn iwaniecOddSieveSeries (Set.Ici (1 : Real)) := by
  intro x hx y hy hxy
  change (1 : Real) ≤ x at hx
  change (1 : Real) ≤ y at hy
  by_cases hyThree : y ≤ 3
  · rw [iwaniecOddSieveSeries_eq_three hx (hxy.trans hyThree),
      iwaniecOddSieveSeries_eq_three hy hyThree]
  · have hyHigh : 3 ≤ y := le_of_not_ge hyThree
    by_cases hxThree : x ≤ 3
    · rw [iwaniecOddSieveSeries_eq_three hx hxThree]
      exact iwaniecOddSieveSeries_antitoneOn_Ici_three
        (show (3 : Real) ∈ Set.Ici 3 by simp)
        (show y ∈ Set.Ici 3 by exact hyHigh) hyHigh
    · have hxHigh : 3 ≤ x := le_of_not_ge hxThree
      exact iwaniecOddSieveSeries_antitoneOn_Ici_three hxHigh hyHigh hxy

theorem iwaniecEvenSieveSeries_deriv_nonpos
    {s : Real} (hs : 2 < s) :
    deriv iwaniecEvenSieveSeries s ≤ 0 := by
  rcases lt_trichotomy s 4 with hlt | heq | hgt
  · rw [iwaniecEvenSieveSeries_deriv_eq_of_lt_four hs hlt]
    have hdenPos : 0 < s - 1 := by linarith
    have hodd : 0 ≤ iwaniecOddSieveSeries (s - 1) :=
      iwaniecOddSieveSeries_nonneg (by linarith)
    have hfirst : -iwaniecOddSieveSeries (s - 1) / (s - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hodd) hdenPos.le
    have hratio : 1 ≤ (3 : Real) / (s - 1) := by
      rw [le_div_iff₀ hdenPos]
      linarith
    linarith
  · subst s
    rw [(iwaniecEvenSieveSeries_hasDerivAt_four).deriv]
    unfold iwaniecOddSeriesKernel
    have hodd : 0 ≤ iwaniecOddSieveSeries ((4 : Real) - 1) :=
      iwaniecOddSieveSeries_nonneg (by norm_num)
    exact neg_nonpos.mpr (div_nonneg hodd (by norm_num))
  · rw [iwaniecEvenSieveSeries_deriv_eq_of_four_lt hgt]
    have hdenPos : 0 < s - 1 := by linarith
    have hodd : 0 ≤ iwaniecOddSieveSeries (s - 1) :=
      iwaniecOddSieveSeries_nonneg (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hodd) hdenPos.le

theorem iwaniecEvenSieveSeries_antitoneOn :
    AntitoneOn iwaniecEvenSieveSeries (Set.Ici (2 : Real)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (2 : Real))
    iwaniecEvenSieveSeries_continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    rcases lt_trichotomy s 4 with hlt | heq | hgt
    · exact (iwaniecEvenSieveSeries_hasDerivAt_of_lt_four hs hlt).differentiableAt.differentiableWithinAt
    · subst s
      exact iwaniecEvenSieveSeries_hasDerivAt_four.differentiableAt.differentiableWithinAt
    · exact (iwaniecEvenSieveSeries_hasDerivAt_of_four_lt hgt).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact iwaniecEvenSieveSeries_deriv_nonpos hs

def iwaniecParitySieveProfile (r : Nat) (s : Real) : Real :=
  if Even r then iwaniecEvenSieveSeries s else iwaniecOddSieveSeries s

theorem iwaniecParitySieveProfile_nonneg
    (r : Nat) {s : Real} (hs : 2 ≤ s) :
    0 ≤ iwaniecParitySieveProfile r s := by
  unfold iwaniecParitySieveProfile
  split
  · exact iwaniecEvenSieveSeries_nonneg hs
  · exact iwaniecOddSieveSeries_nonneg (by linarith)

theorem iwaniecParitySieveProfile_continuousOn
    (r : Nat) :
    ContinuousOn (iwaniecParitySieveProfile r) (Set.Ici (2 : Real)) := by
  unfold iwaniecParitySieveProfile
  split
  · exact iwaniecEvenSieveSeries_continuousOn
  · exact iwaniecOddSieveSeries_continuousOn.mono
      (Set.Ici_subset_Ici.mpr (by norm_num))

theorem iwaniecParitySieveProfile_antitoneOn
    (r : Nat) :
    AntitoneOn (iwaniecParitySieveProfile r) (Set.Ici (2 : Real)) := by
  unfold iwaniecParitySieveProfile
  split
  · exact iwaniecEvenSieveSeries_antitoneOn
  · exact iwaniecOddSieveSeries_antitoneOn.mono
      (Set.Ici_subset_Ici.mpr (by norm_num))

/-- Exact lower endpoint for the parity-dependent profile: 2 for `f`, 1 for
`F`.  In Corollary 1 the corresponding `alpha` endpoint is one larger. -/
def iwaniecParityProfileStart (r : Nat) : Real :=
  if Even r then 2 else 1

theorem one_le_iwaniecParityProfileStart (r : Nat) :
    1 ≤ iwaniecParityProfileStart r := by
  unfold iwaniecParityProfileStart
  split <;> norm_num

theorem iwaniecParitySieveProfile_nonneg_exactDomain
    (r : Nat) {s : Real} (hs : iwaniecParityProfileStart r ≤ s) :
    0 ≤ iwaniecParitySieveProfile r s := by
  unfold iwaniecParityProfileStart at hs
  unfold iwaniecParitySieveProfile
  split_ifs at hs ⊢ with hr
  · exact iwaniecEvenSieveSeries_nonneg hs
  · exact iwaniecOddSieveSeries_nonneg hs

theorem iwaniecParitySieveProfile_continuousOn_exactDomain (r : Nat) :
    ContinuousOn (iwaniecParitySieveProfile r)
      (Set.Ici (iwaniecParityProfileStart r)) := by
  unfold iwaniecParitySieveProfile iwaniecParityProfileStart
  split_ifs with hr
  · exact iwaniecEvenSieveSeries_continuousOn
  · exact iwaniecOddSieveSeries_continuousOn

theorem iwaniecParitySieveProfile_antitoneOn_exactDomain (r : Nat) :
    AntitoneOn (iwaniecParitySieveProfile r)
      (Set.Ici (iwaniecParityProfileStart r)) := by
  unfold iwaniecParitySieveProfile iwaniecParityProfileStart
  split_ifs with hr
  · exact iwaniecEvenSieveSeries_antitoneOn
  · exact iwaniecOddSieveSeries_antitoneOn

end

end Erdos1212Kernel
end
