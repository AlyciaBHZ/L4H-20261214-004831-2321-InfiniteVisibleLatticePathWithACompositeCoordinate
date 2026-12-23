import Erdos1212Kernel.Part012
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Erdos1212Kernel.TaoFirstDerivativeSum -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The literal one-unit increment proof, retaining both endpoint costs and
the number of interior weight differences. -/
theorem taoFirstDerivative_sum_succ_bound (f f' f'' : Real → Real) (a : Real) (m : Nat) {δ D : Real}
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Set.Icc a (a + (m + 1 : Nat)), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a (a + (m + 1 : Nat)), HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc a (a + (m + 1 : Nat)), δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc a (a + (m + 1 : Nat)), |f' t| ≤ 1 / 2)
    (hsecond : ∀ t ∈ Set.Icc a (a + (m + 1 : Nat)), |f'' t| ≤ D) :
    ‖∑ n ∈ Finset.range (m + 1), taoCorputPhase (f (a + n))‖ ≤
      2 * (1 / δ) + (m : Real) * (D * ((2 * Real.pi) / δ ^ 2)) := by
  let z : Nat → Complex := fun n => taoCorputPhase (f (a + n))
  let w : Nat → Complex := fun n => taoFirstDerivativeWeight f (a + n)
  have hloc : ∀ n ≤ m, a + (n : Real) ∈ Set.Icc a (a + (m + 1 : Nat) - 1) := by
    intro n hn
    have hnR : (n : Real) ≤ m := by exact_mod_cast hn
    constructor
    · linarith [Nat.cast_nonneg (α := Real) n]
    · push_cast
      linarith
  have hz : ∀ n ≤ m + 1, ‖z n‖ ≤ 1 := by
    intro n _hn
    exact (taoCorputPhase_norm _).le
  have hw : ∀ n ≤ m, ‖w n‖ ≤ 1 / δ := by
    intro n hn
    exact taoFirstDerivativeWeight_norm_bound f f' hδ hf hlow hhigh (hloc n hn)
  have hvar : ∀ n < m, ‖w (n + 1) - w n‖ ≤ D * ((2 * Real.pi) / δ ^ 2) := by
    intro n hn
    have h := taoFirstDerivativeWeight_variation f f' f'' hδ hD hf hf' hlow hhigh hsecond
      (hloc n (by omega)) (hloc (n + 1) (by omega))
    have hdist : |(a + ((n + 1 : Nat) : Real)) - (a + (n : Real))| = 1 := by
      push_cast
      ring_nf
      norm_num
    simpa only [w, hdist, mul_one] using h
  have hid : (∑ n ∈ Finset.range (m + 1), taoCorputPhase (f (a + n))) =
      ∑ n ∈ Finset.range (m + 1), (z (n + 1) - z n) * w n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ≤ m := by have := Finset.mem_range.mp hn; omega
    obtain ⟨hlo, hhi⟩ := taoPhaseIncrement_bounds f f' hf hlow hhigh (hloc n hn')
    have hne := taoCorputPhase_denominator_ne_zero hδ hlo hhi
    have h := taoFirstDerivative_phase_identity (f (a + n)) (f (a + n + 1)) hne
    simpa only [z, w, taoFirstDerivativeWeight, taoPhaseIncrement, Nat.cast_add, Nat.cast_one, add_assoc] using h
  rw [hid]
  exact taoFirstDerivative_abel_norm_bound z w m (by positivity) (by positivity) hz hw hvar

theorem taoFirstDerivative_sum_bound (f f' f'' : Real → Real) (a : Real) (M : Nat) {δ D : Real}
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Set.Icc a (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a (a + M), HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc a (a + M), δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc a (a + M), |f' t| ≤ 1 / 2)
    (hsecond : ∀ t ∈ Set.Icc a (a + M), |f'' t| ≤ D) :
    ‖∑ n ∈ Finset.range M, taoCorputPhase (f (a + n))‖ ≤
      2 * (1 / δ) + (M : Real) * (D * ((2 * Real.pi) / δ ^ 2)) := by
  cases M with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero, zero_mul, add_zero]
      positivity
  | succ m =>
      have h := taoFirstDerivative_sum_succ_bound f f' f'' a m hδ hD hf hf' hlow hhigh hsecond
      apply h.trans
      have hV : 0 ≤ D * ((2 * Real.pi) / δ ^ 2) := by positivity
      push_cast
      nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFirstDerivativeScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- Proposition 6's first-derivative estimate on an integer-spaced half-open
interval. Its length `M` is bounded by, but not identified with, the real
normalization scale `N`. The explicit fixedValue is independent of all parameters. -/
theorem taoFirstDerivative_scaled_sum_bound (f f' f'' : Real → Real) (a : Real) (M : Nat)
    {A N T : Real} (hA : 1 ≤ A) (hN : 1 ≤ N) (hT : 0 < T) (hMN : (M : Real) ≤ N)
    (hsmall : T ≤ N / (2 * A))
    (hf : ∀ t ∈ Set.Icc a (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a (a + M), HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc a (a + M), T / (A * N) ≤ |f' t|)
    (hfirst : ∀ t ∈ Set.Icc a (a + M), |f' t| ≤ A * T / N)
    (hsecond : ∀ t ∈ Set.Icc a (a + M), |f'' t| ≤ A * T / N ^ 2) :
    ‖∑ n ∈ Finset.range M, taoCorputPhase (f (a + n))‖ / N ≤ (2 + 2 * Real.pi) * A ^ 3 / T := by
  have hAp : 0 < A := by linarith
  have hNp : 0 < N := by linarith
  have hδ : 0 < T / (A * N) := by positivity
  have hD : 0 ≤ A * T / N ^ 2 := by positivity
  have hhalf : A * T / N ≤ 1 / 2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp hsmall
    apply (div_le_iff₀ hNp).2
    nlinarith
  have hraw := taoFirstDerivative_sum_bound f f' f'' a M hδ hD hf hf' hlow
    (fun t ht => (hfirst t ht).trans hhalf) hsecond
  have hV : 0 ≤ (A * T / N ^ 2) * ((2 * Real.pi) / (T / (A * N)) ^ 2) := by positivity
  have hscale := mul_le_mul_of_nonneg_right hMN hV
  have he : (2 * (1 / (T / (A * N))) + N * ((A * T / N ^ 2) *
      ((2 * Real.pi) / (T / (A * N)) ^ 2))) / N = (2 * A + 2 * Real.pi * A ^ 3) / T := by
    field_simp
    <;> ring
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hA3 : A ≤ A ^ 3 := by
    nlinarith [mul_nonneg hAp.le (sub_nonneg.mpr hA2)]
  calc
    _ ≤ (2 * (1 / (T / (A * N))) + N * ((A * T / N ^ 2) *
        ((2 * Real.pi) / (T / (A * N)) ^ 2))) / N :=
      (div_le_div_iff_of_pos_right hNp).2 (hraw.trans (by linarith))
    _ = (2 * A + 2 * Real.pi * A ^ 3) / T := he
    _ ≤ (2 + 2 * Real.pi) * A ^ 3 / T := by
      apply (div_le_div_iff_of_pos_right hT).2
      nlinarith

/-- The deleted right endpoint contributes one unit of norm, not zero.
This is the closed-interval version of the same source proof. -/
theorem taoFirstDerivative_scaled_closed_sum_bound (f f' f'' : Real → Real) (a : Real) (M : Nat)
    {A N T : Real} (hA : 1 ≤ A) (hN : 1 ≤ N) (hT : 0 < T) (hMN : (M : Real) ≤ N)
    (hsmall : T ≤ N / (2 * A))
    (hf : ∀ t ∈ Set.Icc a (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a (a + M), HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc a (a + M), T / (A * N) ≤ |f' t|)
    (hfirst : ∀ t ∈ Set.Icc a (a + M), |f' t| ≤ A * T / N)
    (hsecond : ∀ t ∈ Set.Icc a (a + M), |f'' t| ≤ A * T / N ^ 2) :
    ‖∑ n ∈ Finset.range (M + 1), taoCorputPhase (f (a + n))‖ / N ≤ (3 + 2 * Real.pi) * A ^ 3 / T := by
  have hNp : 0 < N := by linarith
  have hAp : 0 < A := by linarith
  have hbase := taoFirstDerivative_scaled_sum_bound f f' f'' a M hA hN hT hMN hsmall hf hf' hlow hfirst hsecond
  have hTle : T ≤ N := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp hsmall
    nlinarith
  have hA3 : 1 ≤ A ^ 3 := by
    have hA2 : 1 ≤ A ^ 2 := by nlinarith
    nlinarith [mul_nonneg hAp.le (sub_nonneg.mpr hA2)]
  have hend : 1 / N ≤ A ^ 3 / T := by
    calc
      _ ≤ 1 / T := one_div_le_one_div_of_le hT hTle
      _ ≤ A ^ 3 / T := (div_le_div_iff_of_pos_right hT).2 hA3
  rw [Finset.sum_range_succ]
  have hnorm := norm_add_le (∑ n ∈ Finset.range M, taoCorputPhase (f (a + n))) (taoCorputPhase (f (a + M)))
  rw [taoCorputPhase_norm] at hnorm
  calc
    _ ≤ (‖∑ n ∈ Finset.range M, taoCorputPhase (f (a + n))‖ + 1) / N :=
      (div_le_div_iff_of_pos_right hNp).2 hnorm
    _ = ‖∑ n ∈ Finset.range M, taoCorputPhase (f (a + n))‖ / N + 1 / N := add_div _ _ _
    _ ≤ (2 + 2 * Real.pi) * A ^ 3 / T + A ^ 3 / T := add_le_add hbase hend
    _ = (3 + 2 * Real.pi) * A ^ 3 / T := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFirstDerivativeInterval -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- Exact reindexing, including all signs of the integer left endpoint. -/
theorem taoFirstDerivative_sum_Ico_eq_range (f : Real → Real) (a : Int) (M : Nat) :
    (∑ n ∈ Finset.Ico a (a + M), taoCorputPhase (f (n : Real))) =
      ∑ n ∈ Finset.range M, taoCorputPhase (f ((a : Real) + n)) := by
  rw [Int.Ico_eq_finset_map, show (a + (M : Int) - a).toNat = M by omega, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro n _hn
  simp

theorem taoFirstDerivative_sum_Icc_eq_range (f : Real → Real) (a : Int) (M : Nat) :
    (∑ n ∈ Finset.Icc a (a + M), taoCorputPhase (f (n : Real))) =
      ∑ n ∈ Finset.range (M + 1), taoCorputPhase (f ((a : Real) + n)) := by
  rw [Int.Icc_eq_finset_map, show (a + (M : Int) + 1 - a).toNat = M + 1 by omega, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro n _hn
  simp

theorem taoFirstDerivative_integer_interval_bound (f f' f'' : Real → Real) (a b : Int)
    {A N T : Real} (hab : a ≤ b) (hA : 1 ≤ A) (hN : 1 ≤ N) (hT : 0 < T)
    (hlength : (b : Real) - a ≤ N) (hsmall : T ≤ N / (2 * A))
    (hf : ∀ t ∈ Set.Icc (a : Real) b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) b, HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc (a : Real) b, T / (A * N) ≤ |f' t|)
    (hfirst : ∀ t ∈ Set.Icc (a : Real) b, |f' t| ≤ A * T / N)
    (hsecond : ∀ t ∈ Set.Icc (a : Real) b, |f'' t| ≤ A * T / N ^ 2) :
    ‖∑ n ∈ Finset.Ico a b, taoCorputPhase (f (n : Real))‖ / N ≤ (2 + 2 * Real.pi) * A ^ 3 / T := by
  have heInt : a + ((b - a).toNat : Int) = b := by omega
  have heReal : (a : Real) + ((b - a).toNat : Real) = b := by exact_mod_cast heInt
  have hM : ((b - a).toNat : Real) ≤ N := by linarith
  have hsum := taoFirstDerivative_sum_Ico_eq_range f a (b - a).toNat
  rw [heInt] at hsum
  rw [hsum]
  apply taoFirstDerivative_scaled_sum_bound f f' f'' (a : Real) (b - a).toNat hA hN hT hM hsmall
  · simpa only [heReal] using hf
  · simpa only [heReal] using hf'
  · simpa only [heReal] using hlow
  · simpa only [heReal] using hfirst
  · simpa only [heReal] using hsecond

theorem taoFirstDerivative_integer_closed_interval_bound (f f' f'' : Real → Real) (a b : Int)
    {A N T : Real} (hab : a ≤ b) (hA : 1 ≤ A) (hN : 1 ≤ N) (hT : 0 < T)
    (hlength : (b : Real) - a ≤ N) (hsmall : T ≤ N / (2 * A))
    (hf : ∀ t ∈ Set.Icc (a : Real) b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) b, HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc (a : Real) b, T / (A * N) ≤ |f' t|)
    (hfirst : ∀ t ∈ Set.Icc (a : Real) b, |f' t| ≤ A * T / N)
    (hsecond : ∀ t ∈ Set.Icc (a : Real) b, |f'' t| ≤ A * T / N ^ 2) :
    ‖∑ n ∈ Finset.Icc a b, taoCorputPhase (f (n : Real))‖ / N ≤ (3 + 2 * Real.pi) * A ^ 3 / T := by
  have heInt : a + ((b - a).toNat : Int) = b := by omega
  have heReal : (a : Real) + ((b - a).toNat : Real) = b := by exact_mod_cast heInt
  have hM : ((b - a).toNat : Real) ≤ N := by linarith
  have hsum := taoFirstDerivative_sum_Icc_eq_range f a (b - a).toNat
  rw [heInt] at hsum
  rw [hsum]
  apply taoFirstDerivative_scaled_closed_sum_bound f f' f'' (a : Real) (b - a).toNat hA hN hT hM hsmall
  · simpa only [heReal] using hf
  · simpa only [heReal] using hf'
  · simpa only [heReal] using hlow
  · simpa only [heReal] using hfirst
  · simpa only [heReal] using hsecond

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDifferencedOverlapBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorputOverlap_eq_empty_of_length_le (a : Int) (M h : Nat) (hh : M ≤ h) :
    taoCorputOverlap a M h = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  simp only [taoCorputOverlap, taoCorputInterval, Finset.mem_filter, Finset.mem_Ico] at hn
  omega

/-- The actual inner overlap sum in Proposition 9, derived from the
original three derivatives by FTC and the proved first-derivative estimate.
For shifts beyond the actual length, the overlap is proved empty. -/
theorem taoDifferenced_overlap_bound (f f' f'' f''' : Real → Real) (a : Int) (M N h : Nat)
    {A T : Real} (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N) (hh : 0 < h)
    (hsmall : (h : Real) * T / N ≤ (N : Real) / (2 * A))
    (hf : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f'' (f''' t) t)
    (hc''' : ContinuousOn f''' (Set.Icc (a : Real) (a + M)))
    (hsecond : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 2) ≤ |f'' t| ∧ |f'' t| ≤ A * T / (N : Real) ^ 2)
    (hthird : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 3) ≤ |f''' t| ∧ |f''' t| ≤ A * T / (N : Real) ^ 3) :
    ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (f ((n : Real) + h) - f n)‖ / (N : Real) ≤
      (2 + 2 * Real.pi) * A ^ 3 * N / (T * h) := by
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hhp : 0 < (h : Real) := by exact_mod_cast hh
  by_cases hhm : h ≤ M
  · have hnew : 0 < (h : Real) * T / N := by positivity
    have hscale : 1 ≤ (N : Real) := by exact_mod_cast hN
    have hlen : ((M - h : Nat) : Real) ≤ N := by exact_mod_cast (Nat.sub_le M h).trans hMN
    have hloc {x : Real} (hx : x ∈ Set.Icc (a : Real) ((a : Real) + (M - h : Nat))) :
        x ∈ Set.Icc (a : Real) (((a : Real) + M) - h) := by
      simpa only [Nat.cast_sub hhm, add_sub_assoc] using hx
    have hc'' : ContinuousOn f'' (Set.Icc (a : Real) ((a : Real) + M)) :=
      fun t ht => (hf'' t ht).continuousAt.continuousWithinAt
    have hb1 {x : Real} (hx : x ∈ Set.Icc (a : Real) ((a : Real) + (M - h : Nat))) :=
      taoShiftDifference_scaled_bounds f' f'' 1 hAp hNp hT hhp.le hf' hc''
        (fun t ht => (hsecond t ht).1) (fun t ht => (hsecond t ht).2) (hloc hx)
    have hb2 {x : Real} (hx : x ∈ Set.Icc (a : Real) ((a : Real) + (M - h : Nat))) :=
      taoShiftDifference_scaled_bounds f'' f''' 2 hAp hNp hT hhp.le hf'' hc'''
        (fun t ht => (hthird t ht).1) (fun t ht => (hthird t ht).2) (hloc hx)
    have hbase := taoFirstDerivative_scaled_sum_bound
      (taoShiftDifference f h) (taoShiftDifference f' h) (taoShiftDifference f'' h)
      (a : Real) (M - h) hA hscale hnew hlen hsmall
      (fun _x hx => taoShiftDifference_hasDerivAt f f' hhp.le hf (hloc hx))
      (fun _x hx => taoShiftDifference_hasDerivAt f' f'' hhp.le hf' (hloc hx))
      (fun _x hx => by simpa only [pow_one] using (hb1 hx).1)
      (fun _x hx => by simpa only [pow_one] using (hb1 hx).2)
      (fun _x hx => (hb2 hx).2)
    have hsum : (∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (f ((n : Real) + h) - f n)) =
        ∑ n ∈ Finset.range (M - h), taoCorputPhase (taoShiftDifference f h ((a : Real) + n)) := by
      rw [taoCorputOverlap_eq_interval a M h hhm]
      exact taoFirstDerivative_sum_Ico_eq_range (taoShiftDifference f h) a (M - h)
    rw [hsum]
    apply hbase.trans_eq
    field_simp
    <;> ring
  · rw [taoCorputOverlap_eq_empty_of_length_le a M h (by omega), Finset.sum_empty, norm_zero, zero_div]
    positivity

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputShortInterval -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorputInterval_mono (a : Int) {M N : Nat} (hMN : M ≤ N) :
    taoCorputInterval a M ⊆ taoCorputInterval a N := by
  intro n hn
  have h := Finset.mem_Ico.mp hn
  apply Finset.mem_Ico.mpr
  constructor <;> omega

theorem taoCorput_support_sum_mono (z : Int → Complex) (a : Int) {M N : Nat} (hMN : M ≤ N)
    (hz : ∀ n, n ∉ taoCorputInterval a M → z n = 0) :
    taoCorputSum z a N = taoCorputSum z a M := by
  unfold taoCorputSum
  symm
  apply Finset.sum_subset (taoCorputInterval_mono a hMN)
  intro n _hn hnnot
  exact hz n hnnot

theorem taoCorput_support_correlation_mono (z : Int → Complex) (a : Int) {M N : Nat} (hMN : M ≤ N)
    (hz : ∀ n, n ∉ taoCorputInterval a M → z n = 0) (h : Nat) :
    taoCorputCorrelation z a N h = taoCorputCorrelation z a M h := by
  unfold taoCorputCorrelation
  symm
  apply Finset.sum_subset (taoCorputInterval_mono a hMN)
  intro n _hn hnnot
  simp only [hz n hnnot, star_zero, mul_zero]

/-- The source scale N need not equal the number M of summands. Both
the outside normalization and the correlation normalizations remain N. -/
theorem taoCorput_short_exponential_sum_bound (f : Int → Real) (a : Int) (M N H : Nat)
    (hMN : M ≤ N) (hH : 0 < H) (hHN : H ≤ N) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f n)‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (f (n + h) - f n)‖ / (N : Real))) := by
  let z := taoCorputPhaseSequence f a M
  have hz : ∀ n, n ∉ taoCorputInterval a M → z n = 0 := fun n hn => taoCorputPhaseSequence_off f a M hn
  have hzN : ∀ n, n ∉ taoCorputInterval a N → z n = 0 := by
    intro n hn
    apply hz n
    exact fun hm => hn (taoCorputInterval_mono a hMN hm)
  have hu : ∀ n ∈ taoCorputInterval a N, ‖z n‖ ≤ 1 := by
    intro n _hn
    by_cases hm : n ∈ taoCorputInterval a M
    · rw [show z n = taoCorputPhase (f n) from taoCorputPhaseSequence_on f a M hm, taoCorputPhase_norm]
    · rw [hz n hm, norm_zero]
      norm_num
  have h := taoCorput_vdc_source_bound z a N H hH hHN hzN hu
  rw [taoCorput_support_sum_mono z a hMN hz] at h
  simp_rw [taoCorput_support_correlation_mono z a hMN hz] at h
  simpa only [z, taoCorputPhaseSequence_sum, taoCorputPhaseSequence_correlation] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeHarmonic -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoSecondDerivative_reciprocal_sum_le_log (H : Nat) :
    (∑ h ∈ Finset.Icc 1 H, 1 / (h : Real)) ≤ 1 + Real.log H := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_le_one_add_log H

/-- One full differencing step with the actual harmonic sum, before
choosing H or replacing any logarithm by a different parameter. -/
theorem taoSecondDerivative_harmonic_bound (f f' f'' f''' : Real → Real) (a : Int) (M N H : Nat)
    {A T : Real} (hA : 1 ≤ A) (hT : 0 < T) (hMN : M ≤ N) (hH : 0 < H) (hHN : H ≤ N)
    (hsmall : (H : Real) * T / N ≤ (N : Real) / (2 * A))
    (hf : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f'' (f''' t) t)
    (hc''' : ContinuousOn f''' (Set.Icc (a : Real) (a + M)))
    (hsecond : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 2) ≤ |f'' t| ∧ |f'' t| ≤ A * T / (N : Real) ^ 2)
    (hthird : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 3) ≤ |f''' t| ∧ |f''' t| ≤ A * T / (N : Real) ^ 3) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt
        (((2 + 2 * Real.pi) * A ^ 3 * N / (T * H)) * ∑ h ∈ Finset.Icc 1 H, 1 / (h : Real))) := by
  have hN : 0 < N := hH.trans_le hHN
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hHp : 0 < (H : Real) := by exact_mod_cast hH
  have hAp : 0 < A := by linarith
  have hbase := taoCorput_short_exponential_sum_bound (fun n : Int => f (n : Real)) a M N H hMN hH hHN
  have hinner (h : Nat) (hh : h ∈ Finset.Icc 1 H) :
      ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (f (((n + h : Int) : Real)) - f n)‖ / (N : Real) ≤
        (2 + 2 * Real.pi) * A ^ 3 * N / (T * h) := by
    have hh' := Finset.mem_Icc.mp hh
    have hhp : 0 < h := by omega
    have hhR : (h : Real) ≤ H := by exact_mod_cast hh'.2
    have hhsmall : (h : Real) * T / N ≤ (N : Real) / (2 * A) :=
      ((div_le_div_iff_of_pos_right hNp).2 (mul_le_mul_of_nonneg_right hhR hT.le)).trans hsmall
    simpa only [Int.cast_add, Int.cast_natCast] using
      taoDifferenced_overlap_bound f f' f'' f''' a M N h hA hN hT hMN hhp hhsmall hf hf' hf'' hc''' hsecond hthird
  have hsum := Finset.sum_le_sum hinner
  have hsumEq : (∑ h ∈ Finset.Icc 1 H, (2 + 2 * Real.pi) * A ^ 3 * N / (T * h)) =
      ((2 + 2 * Real.pi) * A ^ 3 * N / T) * ∑ h ∈ Finset.Icc 1 H, 1 / (h : Real) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _hh
    ring
  have hbound := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (H : Real) by positivity)
  rw [hsumEq] at hbound
  have hproduct : 1 / (H : Real) * (((2 + 2 * Real.pi) * A ^ 3 * N / T) *
      ∑ h ∈ Finset.Icc 1 H, 1 / (h : Real)) =
      ((2 + 2 * Real.pi) * A ^ 3 * N / (T * H)) * ∑ h ∈ Finset.Icc 1 H, 1 / (h : Real) := by ring
  rw [hproduct] at hbound
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.sqrt_le_sqrt hbound)) (by norm_num))

theorem taoSecondDerivative_log_bound (f f' f'' f''' : Real → Real) (a : Int) (M N H : Nat)
    {A T : Real} (hA : 1 ≤ A) (hT : 0 < T) (hMN : M ≤ N) (hH : 0 < H) (hHN : H ≤ N)
    (hsmall : (H : Real) * T / N ≤ (N : Real) / (2 * A))
    (hf : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f'' (f''' t) t)
    (hc''' : ContinuousOn f''' (Set.Icc (a : Real) (a + M)))
    (hsecond : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 2) ≤ |f'' t| ∧ |f'' t| ≤ A * T / (N : Real) ^ 2)
    (hthird : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 3) ≤ |f''' t| ∧ |f''' t| ≤ A * T / (N : Real) ^ 3) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt
        (((2 + 2 * Real.pi) * A ^ 3 * N / (T * H)) * (1 + Real.log H))) := by
  have hbase := taoSecondDerivative_harmonic_bound f f' f'' f''' a M N H hA hT hMN hH hHN hsmall
    hf hf' hf'' hc''' hsecond hthird
  have hAp : 0 < A := by linarith
  have hC : 0 ≤ (2 + 2 * Real.pi) * A ^ 3 * N / (T * H) := by positivity
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (taoSecondDerivative_reciprocal_sum_le_log H) hC)))
    (by norm_num))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeOptimized -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoSecondDerivative_shift_log_coefficient_bound {A T : Real} {N : Nat}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T)
    (hlo : (N : Real) / (2 * A) ≤ T) (hhi : T ≤ (N : Real) ^ 2 / (2 * A)) :
    ((2 + 2 * Real.pi) * A ^ 3 * N / (T * taoSecondDerivativeShift A T N)) *
      (1 + Real.log (taoSecondDerivativeShift A T N)) ≤
        (4 * (2 + 2 * Real.pi) * A ^ 4 / N) * (1 + Real.log N) := by
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  obtain ⟨hH, hHN, _hsmall⟩ := taoSecondDerivative_shift_admissible hA hN hT hlo hhi
  have hHp : 0 < (taoSecondDerivativeShift A T N : Real) := by exact_mod_cast hH
  have hHone : 1 ≤ (taoSecondDerivativeShift A T N : Real) := by exact_mod_cast hH
  have hHNR : (taoSecondDerivativeShift A T N : Real) ≤ N := by exact_mod_cast hHN
  have hlogle : 1 + Real.log (taoSecondDerivativeShift A T N) ≤ 1 + Real.log N :=
    add_le_add le_rfl (Real.log_le_log hHp hHNR)
  have hlognonneg : 0 ≤ 1 + Real.log (taoSecondDerivativeShift A T N) := by
    linarith [Real.log_nonneg hHone]
  have hC : 0 ≤ (2 + 2 * Real.pi) * A ^ 3 * N / T := by positivity
  have hinv := taoSecondDerivative_shift_inverse_bound hA hN hT hlo hhi
  calc
    _ = (((2 + 2 * Real.pi) * A ^ 3 * N / T) * (1 / (taoSecondDerivativeShift A T N : Real))) *
        (1 + Real.log (taoSecondDerivativeShift A T N)) := by ring
    _ ≤ (((2 + 2 * Real.pi) * A ^ 3 * N / T) * (4 * A * T / (N : Real) ^ 2)) *
        (1 + Real.log N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv hC) hlogle hlognonneg (by positivity)
    _ = _ := by field_simp
      <;> ring

/-- The source's chosen shift is an actual natural number, and is
eliminated from the bound. This is the nontrivial middle parameter regime;
the small/large-T cases and the final log(T) simplification are separate. -/
theorem taoSecondDerivative_middle_bound (f f' f'' f''' : Real → Real) (a : Int) (M N : Nat)
    {A T : Real} (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N)
    (hlo : (N : Real) / (2 * A) ≤ T) (hhi : T ≤ (N : Real) ^ 2 / (2 * A))
    (hf : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f'' (f''' t) t)
    (hc''' : ContinuousOn f''' (Set.Icc (a : Real) (a + M)))
    (hsecond : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 2) ≤ |f'' t| ∧ |f'' t| ≤ A * T / (N : Real) ^ 2)
    (hthird : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 3) ≤ |f''' t| ∧ |f''' t| ≤ A * T / (N : Real) ^ 3) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ / (N : Real) ≤
      2 * (Real.sqrt (4 * A * T / (N : Real) ^ 2) +
        Real.sqrt ((4 * (2 + 2 * Real.pi) * A ^ 4 / N) * (1 + Real.log N))) := by
  obtain ⟨hH, hHN, hsmall⟩ := taoSecondDerivative_shift_admissible hA hN hT hlo hhi
  have hbase := taoSecondDerivative_log_bound f f' f'' f''' a M N (taoSecondDerivativeShift A T N)
    hA hT hMN hH hHN hsmall hf hf' hf'' hc''' hsecond hthird
  have hroot : 1 / Real.sqrt (taoSecondDerivativeShift A T N : Real) ≤
      Real.sqrt (4 * A * T / (N : Real) ^ 2) := by
    calc
      _ = Real.sqrt (1 / (taoSecondDerivativeShift A T N : Real)) := by
        rw [Real.sqrt_div (by norm_num : (0 : Real) ≤ 1), Real.sqrt_one]
      _ ≤ _ := Real.sqrt_le_sqrt (taoSecondDerivative_shift_inverse_bound hA hN hT hlo hhi)
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hroot
    (Real.sqrt_le_sqrt (taoSecondDerivative_shift_log_coefficient_bound hA hN hT hlo hhi))) (by norm_num))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeNormalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoSecondDerivative_middle_log_comparison {A N T : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hsmallA : A ^ 2 ≤ Real.sqrt T)
    (hlo : N / (2 * A) ≤ T) : 1 + Real.log N ≤ 5 * Real.log (2 + T) := by
  have hAp : 0 < A := by linarith
  have hsq := Real.sq_sqrt hT.le
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hAq : A ≤ Real.sqrt T := by nlinarith
  have hq1 : 1 ≤ Real.sqrt T := hA2.trans hsmallA
  have hAT : A ≤ T := by nlinarith
  have hlo' := (div_le_iff₀ (show 0 < 2 * A by positivity)).mp hlo
  have hNbound : N ≤ 2 * T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hAT hT.le]
  have hlog := Real.log_le_log hN hNbound
  rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) (pow_ne_zero 2 hT.ne'), Real.log_pow] at hlog
  have hlogtwo := Real.log_le_log (by norm_num : (0 : Real) < 2) (by linarith : 2 ≤ 2 + T)
  have hlogT := Real.log_le_log hT (by linarith : T ≤ 2 + T)
  have hL := taoSecondDerivative_log_lower hT.le
  norm_num at hlog
  linarith

theorem taoSecondDerivative_log_root_bound {N T : Real} (hN : 0 < N) (hT : 0 < T)
    (hlog : 1 + Real.log N ≤ 5 * Real.log (2 + T)) :
    Real.sqrt ((1 + Real.log N) / N) ≤ 2 * taoSecondDerivativeRate N T := by
  have hq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hL : 0 ≤ Real.log (2 + T) := by linarith [taoSecondDerivative_log_lower hT.le]
  have hproduct : (Real.log (2 + T) / Real.sqrt T) * (Real.sqrt T / N) = Real.log (2 + T) / N := by
    field_simp
  have hAMGM : 4 * (Real.log (2 + T) / N) ≤ (taoSecondDerivativeRate N T) ^ 2 := by
    unfold taoSecondDerivativeRate
    nlinarith [sq_nonneg (Real.log (2 + T) / Real.sqrt T - Real.sqrt T / N)]
  have hdiv := (div_le_div_iff_of_pos_right hN).2 hlog
  rw [mul_div_assoc] at hdiv
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) (taoSecondDerivative_rate_nonneg hN hT), ?_⟩
  have hterm : 0 ≤ Real.log (2 + T) / N := by positivity
  nlinarith

theorem taoSecondDerivative_first_root_bound {A N T : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) :
    Real.sqrt (4 * A * T / N ^ 2) ≤ 2 * A ^ 2 * Real.sqrt T / N := by
  have hAp : 0 < A := by linarith
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hA4 : A ≤ A ^ 4 := by nlinarith [sq_nonneg (A ^ 2 - 1)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 4 * A ^ 4 * T / N ^ 2 :=
      (div_le_div_iff_of_pos_right (sq_pos_of_pos hN)).2 (by nlinarith [mul_le_mul_of_nonneg_right hA4 hT.le])
    _ = (2 * A ^ 2 * Real.sqrt T / N) ^ 2 := by
      rw [div_pow, show (2 * A ^ 2 * Real.sqrt T) ^ 2 = 4 * A ^ 4 * (Real.sqrt T) ^ 2 by ring,
        Real.sq_sqrt hT.le]

theorem taoSecondDerivative_middle_rate_comparison {A N T C : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hC : 1 ≤ C)
    (hsmallA : A ^ 2 ≤ Real.sqrt T) (hlo : N / (2 * A) ≤ T) :
    2 * (Real.sqrt (4 * A * T / N ^ 2) + Real.sqrt ((4 * C * A ^ 4 / N) * (1 + Real.log N))) ≤
      16 * C * A ^ 2 * taoSecondDerivativeRate N T := by
  have hAp : 0 < A := by linarith
  have hCp : 0 < C := by linarith
  have hR := taoSecondDerivative_rate_nonneg hN hT
  have hlog := taoSecondDerivative_middle_log_comparison hA hN hT hsmallA hlo
  have hroot := taoSecondDerivative_log_root_bound hN hT hlog
  have hsqrtC : Real.sqrt C ≤ C := Real.sqrt_le_iff.mpr ⟨hCp.le, by nlinarith⟩
  have hcoeff : (2 * Real.sqrt C * A ^ 2) ^ 2 = 4 * C * A ^ 4 := by
    calc
      _ = 4 * (Real.sqrt C) ^ 2 * A ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hCp.le]
  have hsecond : Real.sqrt ((4 * C * A ^ 4 / N) * (1 + Real.log N)) ≤
      4 * C * A ^ 2 * taoSecondDerivativeRate N T := by
    calc
      _ = Real.sqrt ((2 * Real.sqrt C * A ^ 2) ^ 2 * ((1 + Real.log N) / N)) := by rw [hcoeff]; congr 1 <;> ring
      _ = (2 * Real.sqrt C * A ^ 2) * Real.sqrt ((1 + Real.log N) / N) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ (2 * C * A ^ 2) * (2 * taoSecondDerivativeRate N T) :=
        mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right hsqrtC (sq_nonneg A)]) hroot (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hfirst : Real.sqrt (4 * A * T / N ^ 2) ≤ 2 * A ^ 2 * taoSecondDerivativeRate N T := by
    have hbase := taoSecondDerivative_first_root_bound hA hN hT
    have hL : 0 ≤ Real.log (2 + T) / Real.sqrt T :=
      div_nonneg (by linarith [taoSecondDerivative_log_lower hT.le]) (Real.sqrt_nonneg _)
    unfold taoSecondDerivativeRate
    calc
      _ ≤ 2 * A ^ 2 * Real.sqrt T / N := hbase
      _ = (2 * A ^ 2) * (Real.sqrt T / N) := by ring
      _ ≤ (2 * A ^ 2) * (Real.log (2 + T) / Real.sqrt T + Real.sqrt T / N) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL) (by positivity)
  have hP : 0 ≤ A ^ 2 * taoSecondDerivativeRate N T := mul_nonneg (sq_nonneg _) hR
  have hCP := mul_le_mul_of_nonneg_right hC hP
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeBase -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoSecondDerivative_trivial_sum_bound (f : Real → Real) (a : Int) (M N : Nat)
    (hN : 0 < N) (hMN : M ≤ N) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ / (N : Real) ≤ 1 := by
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hM : (M : Real) ≤ N := by exact_mod_cast hMN
  have hnorm : ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ ≤ (M : Real) := by
    calc
      _ ≤ ∑ n ∈ taoCorputInterval a M, ‖taoCorputPhase (f (n : Real))‖ := norm_sum_le _ _
      _ = _ := by simp [taoCorputPhase_norm, taoCorputInterval, Int.card_Ico]
  apply (div_le_iff₀ hNp).2
  linarith

/-- The k=2 base of Tao's Proposition 10, in its displayed log(2+T)
normalization, with an explicit absolute fixedValue. This consumes the
original FTC, first-derivative, and van der Corput proofs in every regime.
The interval remains the literal integer half-open interval of length M<=N. -/
theorem taoSecondDerivative_proposition10_base (f f' f'' f''' : Real → Real) (a : Int) (M N : Nat)
    {A T : Real} (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N)
    (hf : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : Real) (a + M), HasDerivAt f'' (f''' t) t)
    (hc''' : ContinuousOn f''' (Set.Icc (a : Real) (a + M)))
    (hfirst : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real)) ≤ |f' t| ∧ |f' t| ≤ A * T / (N : Real))
    (hsecond : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 2) ≤ |f'' t| ∧ |f'' t| ≤ A * T / (N : Real) ^ 2)
    (hthird : ∀ t ∈ Set.Icc (a : Real) (a + M), T / (A * (N : Real) ^ 3) ≤ |f''' t| ∧ |f''' t| ≤ A * T / (N : Real) ^ 3) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ / (N : Real) ≤
      (16 * (2 + 2 * Real.pi)) * A ^ 2 * (Real.log (2 + T) / Real.sqrt T + Real.sqrt T / N) := by
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hAp : 0 < A := by linarith
  have hC : 1 ≤ 2 + 2 * Real.pi := by linarith [Real.pi_pos]
  have hR := taoSecondDerivative_rate_nonneg hNp hT
  have hP : 0 ≤ A ^ 2 * taoSecondDerivativeRate N T := mul_nonneg (sq_nonneg _) hR
  have htriv := taoSecondDerivative_trivial_sum_bound f a M N hN hMN
  have htwo : 2 * A ^ 2 * taoSecondDerivativeRate N T ≤
      (16 * (2 + 2 * Real.pi)) * A ^ 2 * taoSecondDerivativeRate N T := by
    have h := mul_le_mul_of_nonneg_right hC hP
    nlinarith
  change ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (f (n : Real))‖ / (N : Real) ≤
    (16 * (2 + 2 * Real.pi)) * A ^ 2 * taoSecondDerivativeRate N T
  by_cases hbigA : Real.sqrt T ≤ A ^ 2
  · exact htriv.trans ((taoSecondDerivative_trivial_large_A hA hNp hT hbigA).trans htwo)
  have hsmallA : A ^ 2 ≤ Real.sqrt T := (lt_of_not_ge hbigA).le
  by_cases hsmall : T ≤ (N : Real) / (2 * A)
  · have hNscale : 1 ≤ (N : Real) := by exact_mod_cast hN
    have hMscale : (M : Real) ≤ N := by exact_mod_cast hMN
    have hbase := taoFirstDerivative_scaled_sum_bound f f' f'' (a : Real) M hA hNscale hT hMscale hsmall
      hf hf' (fun t ht => (hfirst t ht).1) (fun t ht => (hfirst t ht).2) (fun t ht => (hsecond t ht).2)
    rw [← taoFirstDerivative_sum_Ico_eq_range f a M] at hbase
    have hcompare := mul_le_mul_of_nonneg_left
      (taoSecondDerivative_small_T_comparison hA hNp hT hsmallA) (show 0 ≤ 2 + 2 * Real.pi by positivity)
    have hCP : 0 ≤ (2 + 2 * Real.pi) * (A ^ 2 * taoSecondDerivativeRate N T) := by positivity
    apply hbase.trans
    calc
      _ = (2 + 2 * Real.pi) * (A ^ 3 / T) := by ring
      _ ≤ (2 + 2 * Real.pi) * (2 * A ^ 2 * taoSecondDerivativeRate N T) := hcompare
      _ ≤ _ := by nlinarith
  by_cases hlarge : (N : Real) ^ 2 / (2 * A) ≤ T
  · exact htriv.trans ((taoSecondDerivative_trivial_large_T hA hNp hT hlarge).trans htwo)
  have hlo := (lt_of_not_ge hsmall).le
  have hhi := (lt_of_not_ge hlarge).le
  exact (taoSecondDerivative_middle_bound f f' f'' f''' a M N hA hN hT hMN hlo hhi
    hf hf' hf'' hc''' hsecond hthird).trans
    (taoSecondDerivative_middle_rate_comparison hA hNp hT hC hsmallA hlo)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcFamilyBase -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoVdc_family_base (F : Nat → Real → Real) (a : Int) (M N : Nat) {A T C : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N)
    (hC : 16 * (2 + 2 * Real.pi) ≤ C)
    (hF : taoDerivativeHypotheses F 2 (a : Real) ((a : Real) + M) A N T) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (F 0 (n : Real))‖ / (N : Real) ≤
      C * A ^ (2 * taoVdcAlpha 2) * taoVdcRate 2 N T := by
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hbase := taoSecondDerivative_proposition10_base (F 0) (F 1) (F 2) (F 3) a M N hA hN hT hMN
    (hF.1 0 (by omega)) (hF.1 1 (by omega)) (hF.1 2 le_rfl) hF.2.1
    (fun x hx => by simpa only [pow_one] using hF.2.2 1 (by decide) x hx)
    (hF.2.2 2 (by decide)) (hF.2.2 3 (by decide))
  rw [taoVdc_amplitude_two, taoVdcRate_two hNp hT]
  change ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (F 0 (n : Real))‖ / (N : Real) ≤
    C * A ^ 2 * taoSecondDerivativeRate N T
  have hmul := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg A) (taoSecondDerivative_rate_nonneg hNp hT))
  exact hbase.trans (by simpa only [taoSecondDerivativeRate, mul_assoc] using hmul)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcInductionStatement -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoVdcBound (k : Nat) (C : Real) : Prop :=
  ∀ (F : Nat → Real → Real) (a : Int) (M N : Nat) {A T : Real},
    1 ≤ A → 0 < N → 0 < T → M ≤ N →
    taoDerivativeHypotheses F k (a : Real) ((a : Real) + M) A N T →
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (F 0 (n : Real))‖ / (N : Real) ≤
      C * A ^ (2 * taoVdcAlpha k) * taoVdcRate k N T

theorem taoVdcBound_base {C : Real} (hC : 16 * (2 + 2 * Real.pi) ≤ C) : taoVdcBound 2 C := by
  intro F a M N A T hA hN hT hMN hF
  exact taoVdc_family_base F a M N hA hN hT hMN hC hF

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcOverlapInduction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The induction hypothesis is consumed on the literal overlap and on
the actual differentiated family. Shifts beyond M have empty overlap. -/
theorem taoVdc_induction_overlap {k : Nat} {C : Real} (hbound : taoVdcBound k C)
    (F : Nat → Real → Real) (a : Int) (M N h : Nat) {A T : Real}
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N) (hh : 0 < h)
    (hF : taoDerivativeHypotheses F (k + 1) (a : Real) ((a : Real) + M) A N T) :
    ‖∑ n ∈ taoCorputOverlap a M h,
        taoCorputPhase (F 0 ((n : Real) + h) - F 0 (n : Real))‖ / (N : Real) ≤
      C * A ^ (2 * taoVdcAlpha k) * taoVdcRate k N ((h : Real) * T / N) := by
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hhp : 0 < (h : Real) := by exact_mod_cast hh
  have hnew : 0 < (h : Real) * T / N := by positivity
  by_cases hhm : h ≤ M
  · have hlen : M - h ≤ N := (Nat.sub_le M h).trans hMN
    have hEq : ((a : Real) + M) - (h : Real) = (a : Real) + (M - h : Nat) := by
      rw [Nat.cast_sub hhm]
      ring
    have hdiff := taoDerivativeHypotheses_difference hF hAp hNp hT hhp.le
    rw [hEq] at hdiff
    have hih := hbound (fun j => taoShiftDifference (F j) h) a (M - h) N hA hN hnew hlen hdiff
    rw [taoCorputOverlap_eq_interval a M h hhm]
    simpa only [taoShiftDifference, Int.cast_add, Int.cast_natCast] using hih
  · rw [taoCorputOverlap_eq_empty_of_length_le a M h (by omega), Finset.sum_empty, norm_zero, zero_div]
    have hrate := (taoVdcRate_pos k hNp hnew).le
    have hamp : 0 ≤ A ^ (2 * taoVdcAlpha k) := Real.rpow_nonneg hAp.le _
    exact mul_nonneg (mul_nonneg hC hamp) hrate

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcOrderBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoVdc_two_order_le_pow {k : Nat} (hk : 3 ≤ k) : 2 * k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ]
      nlinarith

theorem taoVdc_order_beta_le_half {k : Nat} (hk : 3 ≤ k) :
    (k : Real) * (2 * taoVdcBeta k) ≤ 1 := by
  have hk2 : 2 ≤ k := by omega
  have hden : 0 < (2 : Real) ^ k - 2 := by
    have hpow : (2 : Real) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
    norm_num at hpow
    linarith
  have hpow : 2 * (k : Real) + 2 ≤ (2 : Real) ^ k := by exact_mod_cast taoVdc_two_order_le_pow hk
  unfold taoVdcBeta
  calc
    _ = (2 * (k : Real)) / ((2 : Real) ^ k - 2) := by ring
    _ ≤ 1 := (div_le_iff₀ hden).2 (by linarith)

theorem taoVdc_order_beta_ge_alpha {k : Nat} (hk : 3 ≤ k) :
    taoVdcAlpha k ≤ (k : Real) * taoVdcBeta k := by
  by_cases hk3 : k = 3
  · norm_num [hk3, taoVdcAlpha, taoVdcBeta]
  have hk4 : 4 ≤ k := by omega
  have hkR : (4 : Real) ≤ k := by exact_mod_cast hk4
  have hpow : (2 : Real) ^ k = 4 * (2 : Real) ^ (k - 2) := by
    rw [show k = (k - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hden : 0 < (2 : Real) ^ k - 2 := by
    have hh : (2 : Real) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ k)
    norm_num at hh
    linarith
  unfold taoVdcAlpha taoVdcBeta
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity : (0 : Real) < 2 ^ (k - 2)) hden).2
  have hm := mul_le_mul_of_nonneg_right hkR (show 0 ≤ (2 : Real) ^ (k - 2) by positivity)
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcRegimes -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoVdc_log_factor_lower (k : Nat) {T : Real} (hT : 0 ≤ T) :
    (1 : Real) / 2 ≤ (Real.log (2 + T)) ^ (taoVdcAlpha k) := by
  have hlow := taoSecondDerivative_log_lower hT
  calc
    _ = ((1 : Real) / 2) ^ (1 : Real) := by rw [Real.rpow_one]
    _ ≤ ((1 : Real) / 2) ^ (taoVdcAlpha k) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (taoVdcAlpha_le_one k)
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hlow (taoVdcAlpha_pos k).le

theorem taoVdc_amplitude_ge_one (k : Nat) {A : Real} (hA : 1 ≤ A) :
    1 ≤ A ^ (2 * taoVdcAlpha k) := by
  have ha := taoVdcAlpha_pos k
  exact Real.one_le_rpow hA (by positivity)

/-- The small-T regime is separate: the source's displayed H need not
be at most N here. The original target is already bounded below. -/
theorem taoVdcRate_small_lower {k : Nat} (hk : 3 ≤ k) {N T : Real}
    (hN : 1 ≤ N) (hT : 0 < T) (hsmall : T ≤ 1) : 1 / 2 ≤ taoVdcRate k N T := by
  have hNp : 0 < N := by linarith
  have hbeta := taoVdcBeta_pos (by omega : 2 ≤ k)
  have hQ : N ^ k ≤ N ^ k / T := (le_div_iff₀ hT).2 (by nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ N ^ k by positivity)])
  have hpower : N ^ (taoVdcAlpha k) ≤ (N ^ k / T) ^ (taoVdcBeta k) := by
    calc
      _ ≤ N ^ ((k : Real) * taoVdcBeta k) := Real.rpow_le_rpow_of_exponent_le hN (taoVdc_order_beta_ge_alpha hk)
      _ = (N ^ k) ^ (taoVdcBeta k) := by rw [Real.rpow_mul hNp.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hQ hbeta.le
  have hratio : 1 ≤ (1 / N ^ (taoVdcAlpha k)) * (N ^ k / T) ^ (taoVdcBeta k) := by
    have hh : 1 ≤ (N ^ k / T) ^ (taoVdcBeta k) / N ^ (taoVdcAlpha k) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hNp _)).2 (by simpa using hpower)
    calc
      _ ≤ (N ^ k / T) ^ (taoVdcBeta k) / N ^ (taoVdcAlpha k) := hh
      _ = _ := by ring
  have hlog := taoVdc_log_factor_lower k hT.le
  have hmul := mul_le_mul hratio hlog (by norm_num : (0 : Real) ≤ 1 / 2) (by positivity)
  have hlast : 0 ≤ (T / N ^ k) ^ (taoVdcBeta k) := by positivity
  unfold taoVdcRate
  nlinarith

theorem taoVdcRate_large_lower {k : Nat} (hk : 2 ≤ k) {N T : Real}
    (hN : 0 < N) (hT : 0 < T) (hlarge : N ^ k ≤ T) : 1 ≤ taoVdcRate k N T := by
  have hratio : 1 ≤ T / N ^ k := (le_div_iff₀ (by positivity : 0 < N ^ k)).2 (by simpa using hlarge)
  have hlast := Real.one_le_rpow hratio (taoVdcBeta_pos hk).le
  have hL : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hfirst : 0 ≤ (1 / N ^ (taoVdcAlpha k)) * (N ^ k / T) ^ (taoVdcBeta k) * (Real.log (2 + T)) ^ (taoVdcAlpha k) := by positivity
  unfold taoVdcRate
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcShiftChoice -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVdcRealShift (k : Nat) (N T : Real) : Real := (N ^ k / T) ^ (2 * taoVdcBeta k)
def taoVdcShift (k : Nat) (N : Nat) (T : Real) : Nat := ⌊taoVdcRealShift k N T⌋₊

theorem taoVdcRealShift_bounds {k : Nat} (hk : 3 ≤ k) {N T : Real}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hupper : T ≤ N ^ k) :
    1 ≤ taoVdcRealShift k N T ∧ taoVdcRealShift k N T ≤ N := by
  have hNp : 0 < N := by linarith
  have hTp : 0 < T := by linarith
  have hbeta := taoVdcBeta_pos (by omega : 2 ≤ k)
  have hQlow : 1 ≤ N ^ k / T := (le_div_iff₀ hTp).2 (by simpa using hupper)
  have hQhigh : N ^ k / T ≤ N ^ k := (div_le_iff₀ hTp).2 (by nlinarith [mul_le_mul_of_nonneg_left hT (show 0 ≤ N ^ k by positivity)])
  constructor
  · exact Real.one_le_rpow hQlow (by positivity)
  · unfold taoVdcRealShift
    calc
      _ ≤ (N ^ k) ^ (2 * taoVdcBeta k) := Real.rpow_le_rpow (by positivity) hQhigh (by positivity)
      _ = N ^ ((k : Real) * (2 * taoVdcBeta k)) := by rw [Real.rpow_mul hNp.le, Real.rpow_natCast]
      _ ≤ N ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hN (taoVdc_order_beta_le_half hk)
      _ = N := Real.rpow_one N

theorem taoVdcShift_admissible {k : Nat} (hk : 3 ≤ k) {N : Nat} {T : Real}
    (hN : 0 < N) (hT : 1 ≤ T) (hupper : T ≤ (N : Real) ^ k) :
    0 < taoVdcShift k N T ∧ taoVdcShift k N T ≤ N ∧
      taoVdcRealShift k N T / 2 ≤ (taoVdcShift k N T : Real) ∧
      (taoVdcShift k N T : Real) ≤ taoVdcRealShift k N T := by
  have hN1 : 1 ≤ (N : Real) := by exact_mod_cast hN
  obtain ⟨hRlo, hRhi⟩ := taoVdcRealShift_bounds hk hN1 hT hupper
  exact ⟨Nat.floor_pos.mpr hRlo, Nat.floor_le_of_le hRhi, taoSecondDerivative_floor_half hRlo⟩

theorem taoVdcShift_negative_power {k : Nat} (hk : 3 ≤ k) {N : Nat} {T p : Real}
    (hN : 0 < N) (hT : 1 ≤ T) (hupper : T ≤ (N : Real) ^ k) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (taoVdcShift k N T : Real) ^ (-p) ≤ 2 * (taoVdcRealShift k N T) ^ (-p) := by
  obtain ⟨hH, _hHN, hhalf, _hfull⟩ := taoVdcShift_admissible hk hN hT hupper
  have hR : 0 < taoVdcRealShift k N T := by
    have hh := (taoVdcRealShift_bounds hk (by exact_mod_cast hN) hT hupper).1
    linarith
  have htwo : (2 : Real) ^ p ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) ≤ 2) hp1
  calc
    _ ≤ (taoVdcRealShift k N T / 2) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
    _ = (taoVdcRealShift k N T) ^ (-p) * (2 : Real) ^ p := by
      rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : Real) ≤ 2)]
      exact div_inv_eq_mul _ _
    _ ≤ (taoVdcRealShift k N T) ^ (-p) * 2 := mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hR.le _)
    _ = _ := by ring

theorem taoVdcShift_positive_power {k : Nat} (hk : 3 ≤ k) {N : Nat} {T p : Real}
    (hN : 0 < N) (hT : 1 ≤ T) (hupper : T ≤ (N : Real) ^ k) (hp : 0 ≤ p) :
    (taoVdcShift k N T : Real) ^ p ≤ (taoVdcRealShift k N T) ^ p := by
  have hH := taoVdcShift_admissible hk hN hT hupper
  exact Real.rpow_le_rpow (by positivity) hH.2.2.2 hp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcBalance -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVdcFirst (k : Nat) (N T : Real) : Real :=
  (1 / N ^ (taoVdcAlpha k)) * (N ^ k / T) ^ (taoVdcBeta k) *
    (Real.log (2 + T)) ^ (taoVdcAlpha k)

def taoVdcSecond (k : Nat) (N T : Real) : Real := (T / N ^ k) ^ (taoVdcBeta k)

theorem taoVdcRate_split (k : Nat) (N T : Real) :
    taoVdcRate k N T = taoVdcFirst k N T + taoVdcSecond k N T := rfl

theorem taoVdc_beta_balance {k : Nat} (hk : 2 ≤ k) :
    taoVdcBeta k * (1 - 2 * taoVdcBeta (k + 1)) = 2 * taoVdcBeta (k + 1) := by
  rw [taoVdcBeta_succ hk]
  have hb := taoVdcBeta_pos hk
  field_simp
  <;> ring

theorem taoVdc_ratio_inverse (k : Nat) (p : Real) {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    (T / N ^ k) ^ p = (N ^ k / T) ^ (-p) := by
  have he : T / N ^ k = (N ^ k / T)⁻¹ := by field_simp
  rw [he, ← Real.rpow_neg_eq_inv_rpow]

theorem taoVdc_first_balance {k : Nat} (hk : 2 ≤ k) {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    ((1 / N ^ (taoVdcAlpha k)) * (N ^ (k + 1) / T) ^ (taoVdcBeta k) *
      (Real.log (2 + T)) ^ (taoVdcAlpha k)) * (taoVdcRealShift (k + 1) N T) ^ (-taoVdcBeta k) =
        (taoVdcFirst (k + 1) N T) ^ 2 := by
  have hQ : 0 < N ^ (k + 1) / T := by positivity
  have hL : 0 < Real.log (2 + T) := Real.log_pos (by linarith)
  have ha : taoVdcAlpha k = 2 * taoVdcAlpha (k + 1) := by rw [taoVdcAlpha_succ hk]; ring
  have hNpow : N ^ (taoVdcAlpha k) = (N ^ (taoVdcAlpha (k + 1))) ^ 2 := by
    rw [ha, mul_comm 2, Real.rpow_mul hN.le, Real.rpow_two]
  have hLpow : (Real.log (2 + T)) ^ (taoVdcAlpha k) = ((Real.log (2 + T)) ^ (taoVdcAlpha (k + 1))) ^ 2 := by
    rw [ha, mul_comm 2, Real.rpow_mul hL.le, Real.rpow_two]
  have hQpow : (N ^ (k + 1) / T) ^ (2 * taoVdcBeta (k + 1)) =
      ((N ^ (k + 1) / T) ^ (taoVdcBeta (k + 1))) ^ 2 := by
    rw [mul_comm 2, Real.rpow_mul hQ.le, Real.rpow_two]
  have hcombine : (N ^ (k + 1) / T) ^ (taoVdcBeta k) *
      ((N ^ (k + 1) / T) ^ (2 * taoVdcBeta (k + 1))) ^ (-taoVdcBeta k) =
        (N ^ (k + 1) / T) ^ (2 * taoVdcBeta (k + 1)) := by
    rw [← Real.rpow_mul hQ.le, ← Real.rpow_add hQ]
    congr 1
    nlinarith [taoVdc_beta_balance hk]
  unfold taoVdcRealShift taoVdcFirst
  calc
    _ = (1 / N ^ (taoVdcAlpha k)) * ((N ^ (k + 1) / T) ^ (taoVdcBeta k) *
        ((N ^ (k + 1) / T) ^ (2 * taoVdcBeta (k + 1))) ^ (-taoVdcBeta k)) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k) := by ring
    _ = (1 / N ^ (taoVdcAlpha k)) * (N ^ (k + 1) / T) ^ (2 * taoVdcBeta (k + 1)) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k) := by rw [hcombine]
    _ = _ := by rw [hNpow, hLpow, hQpow]; ring

theorem taoVdc_second_balance {k : Nat} (hk : 2 ≤ k) {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    (T / N ^ (k + 1)) ^ (taoVdcBeta k) * (taoVdcRealShift (k + 1) N T) ^ (taoVdcBeta k) =
      (taoVdcSecond (k + 1) N T) ^ 2 := by
  have hQ : 0 < N ^ (k + 1) / T := by positivity
  unfold taoVdcRealShift taoVdcSecond
  rw [taoVdc_ratio_inverse (k + 1) (taoVdcBeta k) hN hT,
    taoVdc_ratio_inverse (k + 1) (taoVdcBeta (k + 1)) hN hT,
    ← Real.rpow_mul hQ.le, ← Real.rpow_add hQ, ← Real.rpow_two, ← Real.rpow_mul hQ.le]
  congr 1
  nlinarith [taoVdc_beta_balance hk]

theorem taoVdc_amplitude_square {k : Nat} (hk : 2 ≤ k) {A : Real} (hA : 0 ≤ A) :
    A ^ (2 * taoVdcAlpha k) = (A ^ (2 * taoVdcAlpha (k + 1))) ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_mul hA, taoVdcAlpha_succ hk]
  congr 1
  ring

theorem taoVdcShift_root_bound {k : Nat} (hk : 3 ≤ k) {N : Nat} {T : Real}
    (hN : 0 < N) (hT : 1 ≤ T) (hupper : T ≤ (N : Real) ^ k) :
    1 / Real.sqrt (taoVdcShift k N T : Real) ≤ 2 * taoVdcSecond k N T := by
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hTp : 0 < T := by linarith
  have hH := taoVdcShift_negative_power hk hN hT hupper (by norm_num : (0 : Real) ≤ 1 / 2) (by norm_num : (1 : Real) / 2 ≤ 1)
  have hleft : (taoVdcShift k N T : Real) ^ (-(1 / 2 : Real)) = 1 / Real.sqrt (taoVdcShift k N T : Real) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have hright : (taoVdcRealShift k N T) ^ (-(1 / 2 : Real)) = taoVdcSecond k N T := by
    unfold taoVdcRealShift taoVdcSecond
    rw [← Real.rpow_mul (by positivity), taoVdc_ratio_inverse k (taoVdcBeta k) hNp hTp]
    congr 1
    ring
  simpa only [hleft, hright] using hH

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcPowerSums -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators
open MeasureTheory


/-- The source average of negative powers, with its uniform fixedValue
proved by sum-integral comparison rather than a logarithmic substitute. -/
theorem taoVdc_sum_negative_rpow (H : Nat) (hH : 0 < H) {p : Real}
    (hp : 0 ≤ p) (hp1 : p < 1) :
    (∑ h ∈ Finset.Icc 1 H, (h : Real) ^ (-p)) ≤ (H : Real) ^ (1 - p) / (1 - p) := by
  have hH1 : 1 ≤ H := hH
  have hpden : 0 < 1 - p := by linarith
  have htail : (∑ d ∈ Finset.Ico 2 (H + 1), (d : Real) ^ (-p)) ≤
      ((H : Real) ^ (1 - p) - 1) / (1 - p) := by
    calc
      _ = ∑ d ∈ Finset.Ico 2 (H + 1), (((d + 1 : Nat) : Real) - 1) ^ (-p) := by
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      _ ≤ ∫ x in (2 : Real)..(H + 1 : Nat), (x - 1) ^ (-p) := by
        apply @AntitoneOn.sum_le_integral_Ico 2 (H + 1) (fun x : Real => (x - 1) ^ (-p)) (by omega)
        intro x hx y hy hxy
        norm_num at hx hy
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (by linarith)
      _ = ∫ x in (1 : Real)..(H : Real), x ^ (-p) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, show (2 : Real) - 1 = 1 by norm_num] using
          (intervalIntegral.integral_comp_sub_right (a := 2) (b := (H + 1 : Nat)) (fun x : Real => x ^ (-p)) 1)
      _ = _ := by
        rw [integral_rpow (Or.inl (by linarith : -1 < -p))]
        simp only [Real.one_rpow, show -p + 1 = 1 - p by ring]
  rw [← Finset.sum_erase_add (Finset.Icc 1 H) _ (Finset.left_mem_Icc.mpr hH1), add_comm,
    Nat.cast_one, Real.one_rpow, Finset.Icc_erase_left]
  have hnum : 1 + (((H : Real) ^ (1 - p) - 1) / (1 - p)) ≤ (H : Real) ^ (1 - p) / (1 - p) := by
    calc
      _ = ((H : Real) ^ (1 - p) - p) / (1 - p) := by field_simp
        <;> ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hpden).2 (by linarith)
  exact (add_le_add le_rfl htail).trans hnum

theorem taoVdc_average_negative_rpow (H : Nat) (hH : 0 < H) {p : Real}
    (hp : 0 ≤ p) (hphalf : p ≤ 1 / 2) :
    (1 / (H : Real)) * (∑ h ∈ Finset.Icc 1 H, (h : Real) ^ (-p)) ≤ 2 * (H : Real) ^ (-p) := by
  have hHp : 0 < (H : Real) := by exact_mod_cast hH
  have hp1 : p < 1 := by linarith
  have hsum := taoVdc_sum_negative_rpow H hH hp hp1
  have hcoef : 1 / (1 - p) ≤ (2 : Real) := (div_le_iff₀ (by linarith : 0 < 1 - p)).2 (by linarith)
  have he : (H : Real) ^ (1 - p) = (H : Real) * (H : Real) ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hHp, Real.rpow_one]
  calc
    _ ≤ (1 / (H : Real)) * ((H : Real) ^ (1 - p) / (1 - p)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (1 - p)) * (H : Real) ^ (-p) := by rw [he]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hHp.le _)

theorem taoVdc_average_positive_rpow (H : Nat) (hH : 0 < H) {p : Real} (hp : 0 ≤ p) :
    (1 / (H : Real)) * (∑ h ∈ Finset.Icc 1 H, (h : Real) ^ p) ≤ (H : Real) ^ p := by
  have hHp : 0 < (H : Real) := by exact_mod_cast hH
  have hsum : (∑ h ∈ Finset.Icc 1 H, (h : Real) ^ p) ≤ (H : Real) * (H : Real) ^ p := by
    calc
      _ ≤ ∑ _h ∈ Finset.Icc 1 H, (H : Real) ^ p := by
        apply Finset.sum_le_sum
        intro h hh
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hh).2) hp
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  calc
    _ ≤ (1 / (H : Real)) * ((H : Real) * (H : Real) ^ p) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcAveragedRates -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoVdc_average_power_envelope (H : Nat) (hH : 0 < H) {p X Y : Real}
    (hp : 0 ≤ p) (hphalf : p ≤ 1 / 2) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (1 / (H : Real)) * (∑ h ∈ Finset.Icc 1 H, (X * (h : Real) ^ (-p) + Y * (h : Real) ^ p)) ≤
      2 * X * (H : Real) ^ (-p) + Y * (H : Real) ^ p := by
  have hn := mul_le_mul_of_nonneg_left (taoVdc_average_negative_rpow H hH hp hphalf) hX
  have hp' := mul_le_mul_of_nonneg_left (taoVdc_average_positive_rpow H hH hp) hY
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ = X * ((1 / (H : Real)) * ∑ h ∈ Finset.Icc 1 H, (h : Real) ^ (-p)) +
        Y * ((1 / (H : Real)) * ∑ h ∈ Finset.Icc 1 H, (h : Real) ^ p) := by ring
    _ ≤ X * (2 * (H : Real) ^ (-p)) + Y * (H : Real) ^ p := add_le_add hn hp'
    _ = _ := by ring

theorem taoVdc_average_rates (k : Nat) (hk : 2 ≤ k) (N H : Nat) {T : Real}
    (hT : 0 < T) (hH : 0 < H) (hHN : H ≤ N) :
    (1 / (H : Real)) * (∑ h ∈ Finset.Icc 1 H, taoVdcRate k N ((h : Real) * T / N)) ≤
      2 * ((1 / (N : Real) ^ (taoVdcAlpha k)) * ((N : Real) ^ (k + 1) / T) ^ (taoVdcBeta k) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k)) * (H : Real) ^ (-taoVdcBeta k) +
      (T / (N : Real) ^ (k + 1)) ^ (taoVdcBeta k) * (H : Real) ^ (taoVdcBeta k) := by
  have hN : 0 < N := hH.trans_le hHN
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hL : 0 < Real.log (2 + T) := Real.log_pos (by linarith)
  have hsum := Finset.sum_le_sum (fun h (hh : h ∈ Finset.Icc 1 H) => by
    have hhpos : 0 < (h : Real) := by exact_mod_cast (Finset.mem_Icc.mp hh).1
    have hhN : (h : Real) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hh).2.trans hHN
    exact taoVdcRate_difference_bound k hNp hT hhpos hhN)
  apply (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (H : Real) by positivity)).trans
  exact taoVdc_average_power_envelope H hH (taoVdcBeta_pos hk).le (taoVdcBeta_le_half hk) (by positivity) (by positivity)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcBalancedAverage -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The averaged lower-order rate becomes the square of each exact
next-order term. This is the algebra preceding the single square root
in van der Corput, with the floor loss retained. -/
theorem taoVdc_balanced_average {k : Nat} (hk : 2 ≤ k) {N : Nat} {T : Real}
    (hN : 0 < N) (hT : 1 ≤ T) (hupper : T ≤ (N : Real) ^ (k + 1)) :
    (1 / (taoVdcShift (k + 1) N T : Real)) *
      (∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T), taoVdcRate k N ((h : Real) * T / N)) ≤
        4 * (taoVdcFirst (k + 1) N T) ^ 2 + (taoVdcSecond (k + 1) N T) ^ 2 := by
  have hn : 3 ≤ k + 1 := by omega
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hTp : 0 < T := by linarith
  have hL : 0 < Real.log (2 + T) := Real.log_pos (by linarith)
  obtain ⟨hH, hHN, _hhalf, _hfull⟩ := taoVdcShift_admissible hn hN hT hupper
  have hbase := taoVdc_average_rates k hk N (taoVdcShift (k + 1) N T) hTp hH hHN
  have hneg := taoVdcShift_negative_power hn hN hT hupper (taoVdcBeta_pos hk).le
    ((taoVdcBeta_le_half hk).trans (by norm_num : (1 : Real) / 2 ≤ 1))
  have hpos := taoVdcShift_positive_power hn hN hT hupper (taoVdcBeta_pos hk).le
  have hfirst := mul_le_mul_of_nonneg_left hneg (show 0 ≤
    2 * ((1 / (N : Real) ^ (taoVdcAlpha k)) * ((N : Real) ^ (k + 1) / T) ^ (taoVdcBeta k) *
      (Real.log (2 + T)) ^ (taoVdcAlpha k)) by positivity)
  have hsecond := mul_le_mul_of_nonneg_left hpos (show 0 ≤ (T / (N : Real) ^ (k + 1)) ^ (taoVdcBeta k) by positivity)
  apply hbase.trans
  calc
    _ ≤ (2 * ((1 / (N : Real) ^ (taoVdcAlpha k)) * ((N : Real) ^ (k + 1) / T) ^ (taoVdcBeta k) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k))) * (2 * (taoVdcRealShift (k + 1) N T) ^ (-taoVdcBeta k)) +
        (T / (N : Real) ^ (k + 1)) ^ (taoVdcBeta k) * (taoVdcRealShift (k + 1) N T) ^ (taoVdcBeta k) :=
      add_le_add hfirst hsecond
    _ = 4 * (((1 / (N : Real) ^ (taoVdcAlpha k)) * ((N : Real) ^ (k + 1) / T) ^ (taoVdcBeta k) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k)) * (taoVdcRealShift (k + 1) N T) ^ (-taoVdcBeta k)) +
        (T / (N : Real) ^ (k + 1)) ^ (taoVdcBeta k) * (taoVdcRealShift (k + 1) N T) ^ (taoVdcBeta k) := by ring
    _ = _ := by rw [taoVdc_first_balance hk hNp hTp, taoVdc_second_balance hk hNp hTp]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcRootCombination -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoVdc_square_root_majorant {C D P B : Real} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hP : 0 ≤ P) (hB : 0 ≤ B) :
    Real.sqrt (C * D ^ 2 * (4 * P ^ 2 + B ^ 2)) ≤ Real.sqrt C * D * (2 * P + B) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hpoly : 4 * P ^ 2 + B ^ 2 ≤ (2 * P + B) ^ 2 := by nlinarith [mul_nonneg hP hB]
  have hprod := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC (sq_nonneg D))
  have he : (Real.sqrt C * D * (2 * P + B)) ^ 2 = C * D ^ 2 * (2 * P + B) ^ 2 := by
    calc
      _ = (Real.sqrt C) ^ 2 * D ^ 2 * (2 * P + B) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hC]
  rw [he]
  exact hprod

theorem taoVdc_constant_closes_step {C D P B : Real} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hclose : 4 + 4 * Real.sqrt C ≤ C) :
    2 * (2 * B + Real.sqrt C * D * (2 * P + B)) ≤ C * D * (P + B) := by
  have hDP : 0 ≤ D * P := mul_nonneg (by linarith) hP
  have hDB : B ≤ D * B := by nlinarith [mul_le_mul_of_nonneg_right hD hB]
  have hrootB : 0 ≤ Real.sqrt C * D * B := by positivity
  have hmid : 2 * (2 * B + Real.sqrt C * D * (2 * P + B)) ≤
      (4 + 4 * Real.sqrt C) * D * (P + B) := by nlinarith
  have h := mul_le_mul_of_nonneg_right hclose (show 0 ≤ D * (P + B) by positivity)
  exact hmid.trans (by simpa only [mul_assoc] using h)

theorem taoVdc_trivial_from_rate {S C D R : Real} (hS : S ≤ 1) (hC : 2 ≤ C)
    (hD : 1 ≤ D) (hR : 1 / 2 ≤ R) : S ≤ C * D * R := by
  have hCD : 2 ≤ C * D := by nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ C by linarith)]
  have h := mul_le_mul hCD hR (by norm_num : (0 : Real) ≤ 1 / 2) (by nlinarith : 0 ≤ C * D)
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcInductionStep -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoVdcBound_step {k : Nat} (hk : 2 ≤ k) {C : Real}
    (hC0 : 2 ≤ C) (hclose : 4 + 4 * Real.sqrt C ≤ C)
    (hbound : taoVdcBound k C) : taoVdcBound (k + 1) C := by
  intro F a M N A T hA hN hT hMN hF
  have hn : 3 ≤ k + 1 := by omega
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hAp : 0 < A := by linarith
  have htriv := taoSecondDerivative_trivial_sum_bound (F 0) a M N hN hMN
  have hamp : 1 ≤ A ^ (2 * taoVdcAlpha (k + 1)) := taoVdc_amplitude_ge_one (k + 1) hA
  by_cases hsmall : T ≤ 1
  · have hN1Nat : 1 ≤ N := by omega
    have hN1 : 1 ≤ (N : Real) := by exact_mod_cast hN1Nat
    have hrate := taoVdcRate_small_lower hn hN1 hT hsmall
    exact taoVdc_trivial_from_rate htriv hC0 hamp hrate
  by_cases hlarge : (N : Real) ^ (k + 1) ≤ T
  · have hrate := taoVdcRate_large_lower (by omega : 2 ≤ k + 1) hNp hT hlarge
    have hrate' : 1 / 2 ≤ taoVdcRate (k + 1) N T :=
      (show (1 : Real) / 2 ≤ 1 by norm_num).trans hrate
    exact taoVdc_trivial_from_rate htriv hC0 hamp hrate'
  have hTone : 1 ≤ T := (lt_of_not_ge hsmall).le
  have hupper : T ≤ (N : Real) ^ (k + 1) := (lt_of_not_ge hlarge).le
  obtain ⟨hH, hHN, _hhalf, _hfull⟩ := taoVdcShift_admissible hn hN hTone hupper
  have hvdc := taoCorput_short_exponential_sum_bound (fun n : Int => F 0 n) a M N
    (taoVdcShift (k + 1) N T) hMN hH hHN
  have hvdc' : ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (F 0 (n : Real))‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (taoVdcShift (k + 1) N T : Real) + Real.sqrt
        ((1 / (taoVdcShift (k + 1) N T : Real)) *
          ∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T),
            ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (F 0 ((n : Real) + h) - F 0 n)‖ / (N : Real))) := by
    simpa only [Int.cast_add, Int.cast_natCast] using hvdc
  have hinner (h : Nat) (hh : h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T)) :
      ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (F 0 ((n : Real) + h) - F 0 n)‖ / (N : Real) ≤
        C * A ^ (2 * taoVdcAlpha k) * taoVdcRate k N ((h : Real) * T / N) := by
    have hhpos : 0 < h := by have := (Finset.mem_Icc.mp hh).1; omega
    exact taoVdc_induction_overlap hbound F a M N h (by linarith) hA hN hT hMN hhpos hF
  have hsum := Finset.sum_le_sum hinner
  have havg := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (taoVdcShift (k + 1) N T : Real) by positivity)
  have hbalanced := taoVdc_balanced_average hk hN hTone hupper
  have hampEq : A ^ (2 * taoVdcAlpha k) = (A ^ (2 * taoVdcAlpha (k + 1))) ^ 2 :=
    taoVdc_amplitude_square hk hAp.le
  have havgFactor : (1 / (taoVdcShift (k + 1) N T : Real)) *
      (∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T),
        C * A ^ (2 * taoVdcAlpha k) * taoVdcRate k N ((h : Real) * T / N)) =
      (C * A ^ (2 * taoVdcAlpha k)) *
        ((1 / (taoVdcShift (k + 1) N T : Real)) *
          ∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T), taoVdcRate k N ((h : Real) * T / N)) := by
    calc
      _ = (1 / (taoVdcShift (k + 1) N T : Real)) *
          ((C * A ^ (2 * taoVdcAlpha k)) *
            ∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T), taoVdcRate k N ((h : Real) * T / N)) := by
        congr 1
        rw [Finset.mul_sum]
      _ = _ := by ring
  rw [havgFactor] at havg
  have havg' : (1 / (taoVdcShift (k + 1) N T : Real)) *
      (∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T),
        ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (F 0 ((n : Real) + h) - F 0 n)‖ / (N : Real)) ≤
      C * (A ^ (2 * taoVdcAlpha (k + 1))) ^ 2 *
        (4 * (taoVdcFirst (k + 1) N T) ^ 2 + (taoVdcSecond (k + 1) N T) ^ 2) := by
    have hfactor : 0 ≤ C * A ^ (2 * taoVdcAlpha k) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hAp.le _)
    have hh := mul_le_mul_of_nonneg_left hbalanced hfactor
    have htotal := havg.trans hh
    rw [hampEq] at htotal
    simpa only [mul_assoc] using htotal
  have hP : 0 ≤ taoVdcFirst (k + 1) N T := by
    unfold taoVdcFirst
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hB : 0 ≤ taoVdcSecond (k + 1) N T := by
    unfold taoVdcSecond
    exact Real.rpow_nonneg (by positivity) _
  have hsqrt := Real.sqrt_le_sqrt havg'
  have hroot : Real.sqrt (C * (A ^ (2 * taoVdcAlpha (k + 1))) ^ 2 *
      (4 * (taoVdcFirst (k + 1) N T) ^ 2 + (taoVdcSecond (k + 1) N T) ^ 2)) ≤
      Real.sqrt C * A ^ (2 * taoVdcAlpha (k + 1)) *
        (2 * taoVdcFirst (k + 1) N T + taoVdcSecond (k + 1) N T) :=
    taoVdc_square_root_majorant (show 0 ≤ C by linarith)
      (Real.rpow_nonneg hAp.le _) hP hB
  have hsqrt' : Real.sqrt ((1 / (taoVdcShift (k + 1) N T : Real)) *
      (∑ h ∈ Finset.Icc 1 (taoVdcShift (k + 1) N T),
        ‖∑ n ∈ taoCorputOverlap a M h, taoCorputPhase (F 0 ((n : Real) + h) - F 0 n)‖ / (N : Real))) ≤
      Real.sqrt C * A ^ (2 * taoVdcAlpha (k + 1)) *
        (2 * taoVdcFirst (k + 1) N T + taoVdcSecond (k + 1) N T) := hsqrt.trans hroot
  have hshift := taoVdcShift_root_bound hn hN hTone hupper
  have hclose' : 2 * (2 * taoVdcSecond (k + 1) N T +
      Real.sqrt C * A ^ (2 * taoVdcAlpha (k + 1)) *
        (2 * taoVdcFirst (k + 1) N T + taoVdcSecond (k + 1) N T)) ≤
      C * A ^ (2 * taoVdcAlpha (k + 1)) *
        (taoVdcFirst (k + 1) N T + taoVdcSecond (k + 1) N T) :=
    taoVdc_constant_closes_step (show 0 ≤ C by linarith) hamp hP hB hclose
  apply hvdc'.trans
  have hinside := add_le_add hshift hsqrt'
  have htwo := mul_le_mul_of_nonneg_left hinside (by norm_num : (0 : Real) ≤ 2)
  exact htwo.trans (by simpa only [taoVdcRate_split] using hclose')

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcFull -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoVdcConstant : Real := 256

theorem taoVdcConstant_base : 16 * (2 + 2 * Real.pi) ≤ taoVdcConstant := by
  have hp := Real.pi_le_four
  unfold taoVdcConstant
  nlinarith

theorem taoVdcConstant_two : 2 ≤ taoVdcConstant := by norm_num [taoVdcConstant]

theorem taoVdcConstant_closes : 4 + 4 * Real.sqrt taoVdcConstant ≤ taoVdcConstant := by
  have hs : Real.sqrt (256 : Real) = 16 := by
    rw [show (256 : Real) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [taoVdcConstant, hs]
  norm_num

/-- The induction is discharged internally. This is not a conditional
interface requiring a lower-order exponential-sum premise. -/
theorem taoVdcBound_all {k : Nat} (hk : 2 ≤ k) : taoVdcBound k taoVdcConstant := by
  induction k, hk using Nat.le_induction with
  | base => exact taoVdcBound_base taoVdcConstant_base
  | succ n hn ih =>
      exact taoVdcBound_step hn taoVdcConstant_two taoVdcConstant_closes ih

/-- Tao Notes 5, Proposition 10, on the literal integer half-open
interval [a,a+M), with M<=N and an explicit absolute fixedValue 256.
The supplied derivative family contains the actual phase and its first
k+1 derivatives, connected by HasDerivAt on the original interval. -/
theorem taoVdc_proposition10 (F : Nat → Real → Real) (k : Nat) (a : Int) (M N : Nat)
    {A T : Real} (hk : 2 ≤ k) (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N)
    (hF : taoDerivativeHypotheses F k (a : Real) ((a : Real) + M) A N T) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (F 0 (n : Real))‖ / (N : Real) ≤
      256 * A ^ (2 * taoVdcAlpha k) *
        ((1 / (N : Real) ^ (taoVdcAlpha k)) * ((N : Real) ^ k / T) ^ (taoVdcBeta k) *
          (Real.log (2 + T)) ^ (taoVdcAlpha k) +
          (T / (N : Real) ^ k) ^ (taoVdcBeta k)) := by
  simpa only [taoVdcConstant, taoVdcRate] using
    (taoVdcBound_all hk F a M N hA hN hT hMN hF)

theorem taoVdc_proposition10_source_amplitude (F : Nat → Real → Real) (k : Nat) (a : Int) (M N : Nat)
    {A T : Real} (hk : 3 ≤ k) (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hMN : M ≤ N)
    (hF : taoDerivativeHypotheses F k (a : Real) ((a : Real) + M) A N T) :
    ‖∑ n ∈ taoCorputInterval a M, taoCorputPhase (F 0 (n : Real))‖ / (N : Real) ≤
      256 * A ^ (1 / (2 : Real) ^ (k - 3)) *
        ((1 / (N : Real) ^ (1 / (2 : Real) ^ (k - 2))) *
            ((N : Real) ^ k / T) ^ (1 / ((2 : Real) ^ k - 2)) *
            (Real.log (2 + T)) ^ (1 / (2 : Real) ^ (k - 2)) +
          (T / (N : Real) ^ k) ^ (1 / ((2 : Real) ^ k - 2))) := by
  have h := taoVdc_proposition10 F k a M N (by omega) hA hN hT hMN hF
  rw [taoVdc_source_amplitude_exponent hk] at h
  simpa only [taoVdcAlpha, taoVdcBeta] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputLogPhase -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The literal phase used for the zeta Dirichlet polynomial in the source. -/
def taoCorputLogPhase (t x : Real) : Real := -(t / (2 * Real.pi)) * Real.log x

theorem taoCorputLogPhase_shift (t : Real) {x h : Real} (hx : 0 < x) (hxh : 0 < x + h) :
    taoCorputLogPhase t (x + h) - taoCorputLogPhase t x =
      -(t / (2 * Real.pi)) * Real.log (1 + h / x) := by
  have he : 1 + h / x = (x + h) / x := by field_simp <;> ring
  rw [he, Real.log_div hxh.ne' hx.ne']
  unfold taoCorputLogPhase
  ring

theorem taoCorputLogPhase_hasDerivAt (t : Real) {x : Real} (hx : 0 < x) :
    HasDerivAt (taoCorputLogPhase t) (-t / (2 * Real.pi * x)) x := by
  have h := (Real.hasDerivAt_log hx.ne').const_mul (-(t / (2 * Real.pi)))
  apply h.congr_deriv
  ring

theorem taoCorputLogPhase_shift_hasDerivAt (t h : Real) {x : Real} (hx : 0 < x) (hxh : 0 < x + h) :
    HasDerivAt (fun y : Real => taoCorputLogPhase t (y + h) - taoCorputLogPhase t y)
      (t * h / (2 * Real.pi * x * (x + h))) x := by
  have hd := ((taoCorputLogPhase_hasDerivAt t hxh).comp x ((hasDerivAt_id x).add_const h)).sub
    (taoCorputLogPhase_hasDerivAt t hx)
  apply hd.congr_deriv
  simp only [mul_one]
  field_simp [hx.ne', hxh.ne', Real.pi_ne_zero]
  <;> ring

theorem taoCorputLogPhase_cpow (t : Real) {x : Real} (hx : 0 < x) :
    taoCorputPhase (taoCorputLogPhase t x) = (x : Complex) ^ (-(t : Complex) * Complex.I) := by
  have hxC : (x : Complex) ≠ 0 := by exact_mod_cast hx.ne'
  have he : 2 * Real.pi * taoCorputLogPhase t x = -t * Real.log x := by
    unfold taoCorputLogPhase
    field_simp [Real.pi_ne_zero]
    <;> ring
  unfold taoCorputPhase
  rw [he, Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  ring

/-- Direct source consumer for the actual logarithmic phase, with the
exact difference log(1+h/n) rather than an assumed derivative surrogate. -/
theorem taoCorput_logarithmic_sum_bound (t : Real) (a : Int) (N H : Nat)
    (ha : 1 ≤ a) (hH : 0 < H) (hHN : H ≤ N) :
    ‖∑ n ∈ taoCorputInterval a N, taoCorputPhase (taoCorputLogPhase t n)‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖∑ n ∈ taoCorputOverlap a N h,
          taoCorputPhase (-(t / (2 * Real.pi)) * Real.log (1 + (h : Real) / n))‖ / (N : Real))) := by
  have h := taoCorput_exponential_sum_bound (fun n : Int => taoCorputLogPhase t n) a N H hH hHN
  have hcorr (k : Nat) :
      (∑ n ∈ taoCorputOverlap a N k, taoCorputPhase (taoCorputLogPhase t (n + k : Int) - taoCorputLogPhase t n)) =
      ∑ n ∈ taoCorputOverlap a N k, taoCorputPhase (-(t / (2 * Real.pi)) * Real.log (1 + (k : Real) / n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hna := (Finset.mem_Ico.mp hnI).1
    have hn0 : (0 : Real) < (n : Real) := by exact_mod_cast (show (0 : Int) < n by omega)
    have hsum : (0 : Real) < (n : Real) + k := by positivity
    rw [Int.cast_add, Int.cast_natCast, taoCorputLogPhase_shift t hn0 hsum]
  simpa only [hcorr] using h

theorem taoCorput_dirichlet_sum_bound (t : Real) (a : Int) (N H : Nat)
    (ha : 1 ≤ a) (hH : 0 < H) (hHN : H ≤ N) :
    ‖∑ n ∈ taoCorputInterval a N, (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖∑ n ∈ taoCorputOverlap a N h,
          taoCorputPhase (-(t / (2 * Real.pi)) * Real.log (1 + (h : Real) / n))‖ / (N : Real))) := by
  have h := taoCorput_logarithmic_sum_bound t a N H ha hH hHN
  have hsum : (∑ n ∈ taoCorputInterval a N, taoCorputPhase (taoCorputLogPhase t n)) =
      ∑ n ∈ taoCorputInterval a N, (n : Complex) ^ (-(t : Complex) * Complex.I) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnI := Finset.mem_Ico.mp hn
    have hn0 : (0 : Real) < (n : Real) := by exact_mod_cast (show (0 : Int) < n by omega)
    simpa using taoCorputLogPhase_cpow t hn0
  rwa [hsum] at h

/-- Short Dirichlet sums retain the ambient scale N used in the source
zeta reduction; it is not replaced by the shorter length M. -/
theorem taoCorput_short_dirichlet_sum_bound (t : Real) (a : Int) (M N H : Nat)
    (ha : 1 ≤ a) (hMN : M ≤ N) (hH : 0 < H) (hHN : H ≤ N) :
    ‖∑ n ∈ taoCorputInterval a M, (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖∑ n ∈ taoCorputOverlap a M h,
          taoCorputPhase (-(t / (2 * Real.pi)) * Real.log (1 + (h : Real) / n))‖ / (N : Real))) := by
  have h := taoCorput_short_exponential_sum_bound (fun n : Int => taoCorputLogPhase t n) a M N H hMN hH hHN
  have hsum : (∑ n ∈ taoCorputInterval a M, taoCorputPhase (taoCorputLogPhase t n)) =
      ∑ n ∈ taoCorputInterval a M, (n : Complex) ^ (-(t : Complex) * Complex.I) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnI := Finset.mem_Ico.mp hn
    have hn0 : (0 : Real) < (n : Real) := by exact_mod_cast (show (0 : Int) < n by omega)
    simpa using taoCorputLogPhase_cpow t hn0
  have hcorr (k : Nat) :
      (∑ n ∈ taoCorputOverlap a M k, taoCorputPhase (taoCorputLogPhase t (n + k : Int) - taoCorputLogPhase t n)) =
      ∑ n ∈ taoCorputOverlap a M k, taoCorputPhase (-(t / (2 * Real.pi)) * Real.log (1 + (k : Real) / n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hna := (Finset.mem_Ico.mp hnI).1
    have hn0 : (0 : Real) < (n : Real) := by exact_mod_cast (show (0 : Int) < n by omega)
    have hnk : (0 : Real) < (n : Real) + k := by positivity
    rw [Int.cast_add, Int.cast_natCast, taoCorputLogPhase_shift t hn0 hnk]
  simpa only [hsum, hcorr] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLogDerivativeFamily -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoLogDerivativeCoeff (t : Real) : Nat → Real
  | 0 => -(t / (2 * Real.pi))
  | n + 1 => -(n + 1 : Real) * taoLogDerivativeCoeff t n

theorem taoLogDerivativeCoeff_zero (t : Real) :
    taoLogDerivativeCoeff t 0 = -(t / (2 * Real.pi)) := rfl

theorem taoLogDerivativeCoeff_succ (t : Real) (n : Nat) :
    taoLogDerivativeCoeff t (n + 1) = -(n + 1 : Real) * taoLogDerivativeCoeff t n := rfl

theorem taoLogDerivativeCoeff_abs (t : Real) (n : Nat) :
    |taoLogDerivativeCoeff t n| = (n.factorial : Real) * |t| / (2 * Real.pi) := by
  induction n with
  | zero =>
      simp only [taoLogDerivativeCoeff_zero, Nat.factorial_zero, Nat.cast_one, one_mul, abs_neg,
        abs_div, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
  | succ n ih =>
      rw [taoLogDerivativeCoeff_succ, abs_mul, abs_neg, ih, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hn : 0 ≤ (n : Real) + 1 := by positivity
      rw [abs_of_nonneg hn]
      ring

def taoLogDerivativeFamily (t : Real) : Nat → Real → Real
  | 0 => taoCorputLogPhase t
  | n + 1 => fun x => taoLogDerivativeCoeff t n * x ^ (-(n + 1 : Nat) : Int)

theorem taoLogDerivativeFamily_zero (t : Real) :
    taoLogDerivativeFamily t 0 = taoCorputLogPhase t := rfl

theorem taoLogDerivativeFamily_succ (t : Real) (n : Nat) (x : Real) :
    taoLogDerivativeFamily t (n + 1) x =
      taoLogDerivativeCoeff t n * x ^ (-(n + 1 : Nat) : Int) := rfl

theorem taoLogDerivativeFamily_hasDerivAt (t : Real) (j : Nat) {x : Real} (hx : 0 < x) :
    HasDerivAt (taoLogDerivativeFamily t j) (taoLogDerivativeFamily t (j + 1) x) x := by
  cases j with
  | zero =>
      have h := taoCorputLogPhase_hasDerivAt t hx
      apply h.congr_deriv
      simp only [taoLogDerivativeFamily_succ, taoLogDerivativeCoeff_zero]
      rw [zpow_neg, zpow_natCast]
      norm_num
      field_simp [Real.pi_ne_zero, hx.ne']
      <;> ring
  | succ n =>
      have h := (hasDerivAt_zpow (-(n + 1 : Nat) : Int) x (Or.inl hx.ne')).const_mul
        (taoLogDerivativeCoeff t n)
      apply h.congr_deriv
      change _ = taoLogDerivativeCoeff t (n + 1) * x ^ (-((n + 2 : Nat) : Int))
      have he : (-((n + 1 : Nat) : Int) - 1) = -((n + 2 : Nat) : Int) := by omega
      rw [he, taoLogDerivativeCoeff_succ]
      push_cast
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLogDerivativeBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoLogFrequency (t : Real) : Real := |t| / (2 * Real.pi)

def taoLogDerivativeAmplitude (k : Nat) : Real :=
  (2 : Real) ^ (k + 1) * ((k + 1).factorial : Real)

theorem taoLogFrequency_nonneg (t : Real) : 0 ≤ taoLogFrequency t := by
  unfold taoLogFrequency
  positivity

theorem taoLogFrequency_pos {t : Real} (ht : t ≠ 0) : 0 < taoLogFrequency t := by
  unfold taoLogFrequency
  positivity

theorem taoLogDerivativeFamily_succ_abs (t : Real) (n : Nat) {x : Real} (hx : 0 < x) :
    |taoLogDerivativeFamily t (n + 1) x| =
      (n.factorial : Real) * taoLogFrequency t / x ^ (n + 1) := by
  rw [taoLogDerivativeFamily_succ, abs_mul, taoLogDerivativeCoeff_abs, abs_zpow,
    abs_of_pos hx, zpow_neg, zpow_natCast]
  unfold taoLogFrequency
  ring

theorem taoLogDerivativeAmplitude_one_le (k : Nat) : 1 ≤ taoLogDerivativeAmplitude k := by
  unfold taoLogDerivativeAmplitude
  have hpow : (1 : Real) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hfac : (1 : Real) ≤ ((k + 1).factorial : Real) := by exact_mod_cast Nat.factorial_pos (k + 1)
  nlinarith [mul_le_mul hpow hfac (by norm_num : (0 : Real) ≤ 1) (by positivity : 0 ≤ (2 : Real) ^ (k + 1))]

theorem taoLogDerivativeAmplitude_two_pow {k j : Nat} (hj : j ≤ k + 1) :
    (2 : Real) ^ j ≤ taoLogDerivativeAmplitude k := by
  have hpow : (2 : Real) ^ j ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hj
  have hfac : (1 : Real) ≤ ((k + 1).factorial : Real) := by exact_mod_cast Nat.factorial_pos (k + 1)
  unfold taoLogDerivativeAmplitude
  nlinarith [mul_le_mul_of_nonneg_left hfac (show 0 ≤ (2 : Real) ^ (k + 1) by positivity)]

theorem taoLogDerivativeAmplitude_factorial {k j : Nat} (hj : 1 ≤ j) (hjk : j ≤ k + 1) :
    ((j - 1).factorial : Real) ≤ taoLogDerivativeAmplitude k := by
  have hindex : j - 1 ≤ k + 1 := (Nat.sub_le j 1).trans hjk
  have hfacNat := Nat.factorial_le hindex
  have hfac : ((j - 1).factorial : Real) ≤ ((k + 1).factorial : Real) := by exact_mod_cast hfacNat
  have hpow : (1 : Real) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hfac0 : 0 ≤ ((j - 1).factorial : Real) := by positivity
  unfold taoLogDerivativeAmplitude
  exact hfac.trans (by nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ ((k + 1).factorial : Real) by positivity)])

theorem taoLogDerivativeFamily_abs (t : Real) {j : Nat} (hj : 1 ≤ j) {x : Real} (hx : 0 < x) :
    |taoLogDerivativeFamily t j x| =
      ((j - 1).factorial : Real) * taoLogFrequency t / x ^ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa only [Nat.add_comm, Nat.add_sub_cancel_left] using! taoLogDerivativeFamily_succ_abs t n hx

theorem taoLogDerivativeFamily_dyadic_bounds (t : Real) (k j : Nat) {N x : Real}
    (hN : 0 < N) (hj : j ∈ Finset.Icc 1 (k + 1)) (hx : x ∈ Set.Icc N (2 * N)) :
    taoLogFrequency t / (taoLogDerivativeAmplitude k * N ^ j) ≤
        |taoLogDerivativeFamily t j x| ∧
      |taoLogDerivativeFamily t j x| ≤
        taoLogDerivativeAmplitude k * taoLogFrequency t / N ^ j := by
  have hj' := Finset.mem_Icc.mp hj
  have hxpos : 0 < x := hN.trans_le hx.1
  have hfreq := taoLogFrequency_nonneg t
  have hA := taoLogDerivativeAmplitude_one_le k
  have hApos : 0 < taoLogDerivativeAmplitude k := lt_of_lt_of_le zero_lt_one hA
  have hfac0 : 0 ≤ ((j - 1).factorial : Real) := by positivity
  have hfac1 : 1 ≤ ((j - 1).factorial : Real) := by exact_mod_cast Nat.factorial_pos (j - 1)
  have hfacA := taoLogDerivativeAmplitude_factorial hj'.1 hj'.2
  have hNpow : N ^ j ≤ x ^ j := pow_le_pow_left₀ hN.le hx.1 j
  have hxpow : x ^ j ≤ (2 * N) ^ j := pow_le_pow_left₀ hxpos.le hx.2 j
  have htwoA := taoLogDerivativeAmplitude_two_pow hj'.2
  have htwoN : (2 * N) ^ j ≤ taoLogDerivativeAmplitude k * N ^ j := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right htwoA (pow_nonneg hN.le j)
  rw [taoLogDerivativeFamily_abs t hj'.1 hxpos]
  constructor
  · have hden : x ^ j ≤ taoLogDerivativeAmplitude k * N ^ j := hxpow.trans htwoN
    have hinv : 1 / (taoLogDerivativeAmplitude k * N ^ j) ≤ 1 / x ^ j :=
      one_div_le_one_div_of_le (pow_pos hxpos j) hden
    have hfirst := mul_le_mul_of_nonneg_left hinv hfreq
    have hsecond := mul_le_mul_of_nonneg_right hfac1 (show 0 ≤ taoLogFrequency t / x ^ j by positivity)
    calc
      _ = taoLogFrequency t * (1 / (taoLogDerivativeAmplitude k * N ^ j)) := by ring
      _ ≤ taoLogFrequency t * (1 / x ^ j) := hfirst
      _ = taoLogFrequency t / x ^ j := by ring
      _ ≤ (j - 1).factorial * (taoLogFrequency t / x ^ j) := by nlinarith
      _ = (j - 1).factorial * taoLogFrequency t / x ^ j := by ring
  · have hinv : 1 / x ^ j ≤ 1 / N ^ j := one_div_le_one_div_of_le (pow_pos hN j) hNpow
    have hcoef := mul_le_mul_of_nonneg_right hfacA hfreq
    calc
      _ = (((j - 1).factorial : Real) * taoLogFrequency t) * (1 / x ^ j) := by ring
      _ ≤ (taoLogDerivativeAmplitude k * taoLogFrequency t) * (1 / N ^ j) :=
        mul_le_mul hcoef hinv (by positivity)
          (mul_nonneg (zero_le_one.trans (taoLogDerivativeAmplitude_one_le k)) hfreq)
      _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLogDerivativeConsumer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoLogDerivativeHypotheses (t : Real) (k : Nat) {N : Real} (hN : 0 < N) :
    taoDerivativeHypotheses (taoLogDerivativeFamily t) k N (2 * N)
      (taoLogDerivativeAmplitude k) N (taoLogFrequency t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j _hj x hx
    exact taoLogDerivativeFamily_hasDerivAt t j (hN.trans_le hx.1)
  · intro x hx
    exact (taoLogDerivativeFamily_hasDerivAt t (k + 1) (hN.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro j hj x hx
    exact taoLogDerivativeFamily_dyadic_bounds t k j hN hj hx

/-- The fully proved arbitrary-order estimate applied to the literal
logarithmic phase on one dyadic integer block. -/
theorem taoLogPhase_vdc_bound (t : Real) (k N : Nat) (hk : 2 ≤ k) (hN : 0 < N) (ht : t ≠ 0) :
    ‖∑ n ∈ taoCorputInterval (N : Int) N,
        taoCorputPhase (taoCorputLogPhase t (n : Real))‖ / (N : Real) ≤
      256 * (taoLogDerivativeAmplitude k) ^ (2 * taoVdcAlpha k) *
        taoVdcRate k N (taoLogFrequency t) := by
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hA := taoLogDerivativeAmplitude_one_le k
  have hT := taoLogFrequency_pos ht
  have hF0 := taoLogDerivativeHypotheses t k hNp
  have hF : taoDerivativeHypotheses (taoLogDerivativeFamily t) k (N : Real)
      ((N : Real) + N) (taoLogDerivativeAmplitude k) N (taoLogFrequency t) := by
    convert hF0 using 1 <;> ring
  have h := taoVdc_proposition10 (taoLogDerivativeFamily t) k (N : Int) N N
    hk hA hN hT le_rfl hF
  simpa only [taoLogDerivativeFamily_zero, taoVdcRate] using h

/-- Actual x^(-it) Dirichlet polynomial consumer. The equality to the
phase sum is proved term by term on positive integers. -/
theorem taoLogDirichlet_vdc_bound (t : Real) (k N : Nat) (hk : 2 ≤ k) (hN : 0 < N) (ht : t ≠ 0) :
    ‖∑ n ∈ taoCorputInterval (N : Int) N,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      256 * (taoLogDerivativeAmplitude k) ^ (2 * taoVdcAlpha k) *
        taoVdcRate k N (taoLogFrequency t) := by
  have h := taoLogPhase_vdc_bound t k N hk hN ht
  have hsum : (∑ n ∈ taoCorputInterval (N : Int) N,
      taoCorputPhase (taoCorputLogPhase t (n : Real))) =
      ∑ n ∈ taoCorputInterval (N : Int) N,
        (n : Complex) ^ (-(t : Complex) * Complex.I) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnleft := (Finset.mem_Ico.mp hn).1
    have hnpos : (0 : Real) < (n : Real) := by
      exact_mod_cast (show (0 : Int) < n by omega)
    exact taoCorputLogPhase_cpow t hnpos
  rwa [hsum] at h

theorem taoLogDirichlet_vdc_source_amplitude (t : Real) (k N : Nat)
    (hk : 3 ≤ k) (hN : 0 < N) (ht : t ≠ 0) :
    ‖∑ n ∈ taoCorputInterval (N : Int) N,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      256 * (taoLogDerivativeAmplitude k) ^ (1 / (2 : Real) ^ (k - 3)) *
        ((1 / (N : Real) ^ (1 / (2 : Real) ^ (k - 2))) *
            ((N : Real) ^ k / taoLogFrequency t) ^ (1 / ((2 : Real) ^ k - 2)) *
            (Real.log (2 + taoLogFrequency t)) ^ (1 / (2 : Real) ^ (k - 2)) +
          (taoLogFrequency t / (N : Real) ^ k) ^ (1 / ((2 : Real) ^ k - 2))) := by
  have h := taoLogDirichlet_vdc_bound t k N (by omega) hN ht
  rw [taoVdc_source_amplitude_exponent hk] at h
  simpa only [taoVdcRate, taoVdcAlpha, taoVdcBeta] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLogAmplitudeUniform -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoLog_nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      omega

theorem taoLogDerivativeAmplitude_pow_bound (k : Nat) :
    taoLogDerivativeAmplitude k ≤ (2 : Real) ^ ((k + 1) + (k + 1) ^ 2) := by
  have hfacNat := Nat.factorial_le_pow (k + 1)
  have hnNat := taoLog_nat_le_two_pow (k + 1)
  have hfac : (((k + 1).factorial : Nat) : Real) ≤ (((k + 1 : Nat) : Real) ^ (k + 1)) := by
    exact_mod_cast hfacNat
  have hn : ((k + 1 : Nat) : Real) ≤ (2 : Real) ^ (k + 1) := by exact_mod_cast hnNat
  have hpow : (((k + 1 : Nat) : Real) ^ (k + 1)) ≤ ((2 : Real) ^ (k + 1)) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) hn (k + 1)
  unfold taoLogDerivativeAmplitude
  calc
    _ ≤ (2 : Real) ^ (k + 1) * (((k + 1 : Nat) : Real) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ ≤ (2 : Real) ^ (k + 1) * (((2 : Real) ^ (k + 1)) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [← pow_mul, ← pow_add]
      congr 1 <;> ring

theorem taoLog_amplitude_exponent_budget {k : Nat} (hk : 3 ≤ k) :
    (k + 1) + (k + 1) ^ 2 ≤ 32 * 2 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hindex : n + 1 - 3 = (n - 3) + 1 := by omega
      have hpoly : (n + 2) + (n + 2) ^ 2 ≤ 2 * ((n + 1) + (n + 1) ^ 2) := by
        nlinarith
      calc
        _ ≤ 2 * ((n + 1) + (n + 1) ^ 2) := hpoly
        _ ≤ 2 * (32 * 2 ^ (n - 3)) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [hindex, pow_succ] <;> ring

theorem taoLogDerivativeAmplitude_source_uniform {k : Nat} (hk : 3 ≤ k) :
    taoLogDerivativeAmplitude k ^ (1 / (2 : Real) ^ (k - 3)) ≤ (2 : Real) ^ 32 := by
  have hA := taoLogDerivativeAmplitude_pow_bound k
  have hAr : 0 ≤ taoLogDerivativeAmplitude k :=
    zero_le_one.trans (taoLogDerivativeAmplitude_one_le k)
  have hr : 0 ≤ (1 : Real) / (2 : Real) ^ (k - 3) := by positivity
  have hmono := Real.rpow_le_rpow hAr hA hr
  have hbudget : (((k + 1) + (k + 1) ^ 2 : Nat) : Real) /
      (2 : Real) ^ (k - 3) ≤ 32 := by
    have hh : (((k + 1) + (k + 1) ^ 2 : Nat) : Real) ≤
        (32 * 2 ^ (k - 3) : Nat) := by exact_mod_cast taoLog_amplitude_exponent_budget hk
    norm_num at hh ⊢
    exact (div_le_iff₀ (by positivity : (0 : Real) < 2 ^ (k - 3))).2 (by simpa only [mul_comm] using hh)
  calc
    _ ≤ ((2 : Real) ^ ((k + 1) + (k + 1) ^ 2)) ^
        (1 / (2 : Real) ^ (k - 3)) := hmono
    _ = (2 : Real) ^ ((((k + 1) + (k + 1) ^ 2 : Nat) : Real) /
        (2 : Real) ^ (k - 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : Real) ≤ 2)]
      congr 1
      ring
    _ ≤ (2 : Real) ^ (32 : Real) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget
    _ = _ := Real.rpow_natCast 2 32

theorem taoLogDerivativeAmplitude_two_uniform :
    taoLogDerivativeAmplitude 2 ^ (2 * taoVdcAlpha 2) ≤ (2 : Real) ^ 32 := by
  norm_num [taoLogDerivativeAmplitude, taoVdcAlpha]

theorem taoLogDerivativeAmplitude_uniform {k : Nat} (hk : 2 ≤ k) :
    taoLogDerivativeAmplitude k ^ (2 * taoVdcAlpha k) ≤ (2 : Real) ^ 32 := by
  by_cases hk2 : k = 2
  · simpa only [hk2] using taoLogDerivativeAmplitude_two_uniform
  · have hk3 : 3 ≤ k := by omega
    rw [taoVdc_source_amplitude_exponent hk3]
    exact taoLogDerivativeAmplitude_source_uniform hk3

end

end Erdos1212Kernel
end
