import Erdos1212Kernel.Part011
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/- Erdos1212Kernel.AlgebraicCorridorAhBonferroni -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

noncomputable def corridorAh
    (Q : Finset ℕ) (h lower T : ℕ) : ℕ := by
  classical
  exact ((corridorInterval lower T).filter fun n =>
    h ∣ n ∧ corridorAvoidsPrimeState Q n).card

noncomputable def corridorLowerAhSum
    (Q : Finset ℕ) (r h lower T : ℕ) : ℤ := by
  classical
  exact ∑ n ∈ corridorInterval lower T,
    if h ∣ n then corridorLowerBonferroniWeight Q r n else 0

noncomputable def corridorUpperAhSum
    (Q : Finset ℕ) (r h lower T : ℕ) : ℤ := by
  classical
  exact ∑ n ∈ corridorInterval lower T,
    if h ∣ n then corridorUpperBonferroniWeight Q r n else 0

theorem corridorLowerAhSum_le_card
    (Q : Finset ℕ) (r h lower T : ℕ) :
    corridorLowerAhSum Q r h lower T ≤ corridorAh Q h lower T := by
  classical
  unfold corridorLowerAhSum corridorAh
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hh : h ∣ n
  · by_cases havoid : corridorAvoidsPrimeState Q n
    · simpa [hh, havoid, corridorAvoidsIndicator] using
        corridorLowerBonferroniWeight_le_indicator Q r n
    · simpa [hh, havoid, corridorAvoidsIndicator] using
        corridorLowerBonferroniWeight_le_indicator Q r n
  · simp [hh]

theorem corridorAh_card_le_UpperAhSum
    (Q : Finset ℕ) (r h lower T : ℕ) :
    (corridorAh Q h lower T : ℤ) ≤ corridorUpperAhSum Q r h lower T := by
  classical
  unfold corridorUpperAhSum corridorAh
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hh : h ∣ n
  · by_cases havoid : corridorAvoidsPrimeState Q n
    · simpa [hh, havoid, corridorAvoidsIndicator] using
        corridor_indicator_le_UpperBonferroniWeight Q r n
    · simpa [hh, havoid, corridorAvoidsIndicator] using
        corridor_indicator_le_UpperBonferroniWeight Q r n
  · simp [hh]

noncomputable def corridorSubsetMultipleCountWith
    (h : ℕ) (subset : Finset ℕ) (lower T : ℕ) : ℕ := by
  classical
  exact ((corridorInterval lower T).filter fun n =>
    h ∣ n ∧ corridorSubsetDivides subset n).card

theorem corridorLowerAhSum_eq_subset_multiple_sum
    (Q : Finset ℕ) (r h lower T : ℕ) :
    corridorLowerAhSum Q r h lower T =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        (-1 : ℤ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T := by
  classical
  unfold corridorLowerAhSum
  simp_rw [corridorLowerBonferroniWeight_eq_subset_sum,
    corridorDividingTruncatedSubsets, Finset.sum_filter]
  have hdistrib : ∀ n,
      (if h ∣ n then
        ∑ subset ∈ rosserTruncatedSubsets Q r,
          if corridorSubsetDivides subset n then (-1 : ℤ) ^ subset.card else 0
        else 0) =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        if h ∣ n then
          (if corridorSubsetDivides subset n then (-1 : ℤ) ^ subset.card else 0)
        else 0 := by
    intro n
    by_cases hh : h ∣ n <;> simp [hh]
  simp_rw [hdistrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro subset hsubset
  unfold corridorSubsetMultipleCountWith
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hh : h ∣ n <;>
    by_cases hdiv : corridorSubsetDivides subset n <;> simp [hh, hdiv]

theorem corridorUpperAhSum_eq_subset_multiple_sum
    (Q : Finset ℕ) (r h lower T : ℕ) :
    corridorUpperAhSum Q r h lower T =
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℤ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T := by
  classical
  unfold corridorUpperAhSum
  simp_rw [corridorUpperBonferroniWeight_eq_subset_sum,
    corridorDividingEvenTruncatedSubsets, Finset.sum_filter]
  have hdistrib : ∀ n,
      (if h ∣ n then
        ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
          if corridorSubsetDivides subset n then (-1 : ℤ) ^ subset.card else 0
        else 0) =
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        if h ∣ n then
          (if corridorSubsetDivides subset n then (-1 : ℤ) ^ subset.card else 0)
        else 0 := by
    intro n
    by_cases hh : h ∣ n <;> simp [hh]
  simp_rw [hdistrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro subset hsubset
  unfold corridorSubsetMultipleCountWith
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hh : h ∣ n <;>
    by_cases hdiv : corridorSubsetDivides subset n <;> simp [hh, hdiv]

theorem corridor_h_coprime_subsetProduct
    {h : ℕ} {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q) :
    Nat.Coprime h (∏ q ∈ subset, q) := by
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  exact hcop q (hsubset hq)

theorem corridor_h_mul_subsetProduct_dvd_iff
    {h : ℕ} {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q) (n : ℕ) :
    h * (∏ q ∈ subset, q) ∣ n ↔
      h ∣ n ∧ corridorSubsetDivides subset n := by
  rw [corridorSubsetDivides_iff_prod_dvd hsubset hprime]
  constructor
  · intro hd
    exact ⟨(dvd_mul_right h _).trans hd, (dvd_mul_left _ _).trans hd⟩
  · rintro ⟨hh, hs⟩
    exact (corridor_h_coprime_subsetProduct hsubset hcop).mul_dvd_of_dvd_of_dvd hh hs

theorem corridorSubsetMultipleCountWith_error
    {h : ℕ} {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q)
    (hh : 0 < h) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    |(corridorSubsetMultipleCountWith h subset lower T : ℝ) -
        (T : ℝ) / (h * (∏ q ∈ subset, q) : ℕ)| ≤ 1 := by
  classical
  let d := h * (∏ q ∈ subset, q)
  let lowerBase := lower - 1
  have hdPos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos hh (Finset.prod_pos fun q hq => (hprime q (hsubset hq)).pos)
  have hd : d ≠ 0 := hdPos.ne'
  have hinterval : Finset.Ico lower (lower + T) =
      Finset.Ioc lowerBase (lowerBase + T) := by
    ext n
    dsimp [lowerBase]
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  unfold corridorSubsetMultipleCountWith
  rw [corridorInterval_eq_Ico, hinterval]
  have hfilter :
      ((Finset.Ioc lowerBase (lowerBase + T)).filter fun n =>
        h ∣ n ∧ corridorSubsetDivides subset n) =
      ((Finset.Ioc lowerBase (lowerBase + T)).filter fun n => d ∣ n) := by
    ext n
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ =>
      (corridor_h_mul_subsetProduct_dvd_iff hsubset hprime hcop n).symm)
  rw [hfilter, card_Ioc_filter_dvd_eq_div_sub d lowerBase (lowerBase + T) (by omega)]
  have hrem := vaughanIntervalSieve_abs_rem_le_one Q lowerBase T d hprime hd
  rw [vaughanIntervalSieve_rem_eq Q lowerBase T d hprime hd] at hrem
  dsimp [d] at hrem ⊢
  convert hrem using 1 <;> field_simp [hd] <;> ring

theorem corridorLowerAh_main_sub_card_le
    {h lower : ℕ} (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q)
    (r : ℕ) (hh : 0 < h) (hlower : 0 < lower) (T : ℕ) :
    (T : ℝ) / h * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card ≤
      (corridorLowerAhSum Q r h lower T : ℝ) := by
  classical
  have hsum := corridorLowerAhSum_eq_subset_multiple_sum Q r h lower T
  have hsumR := congrArg (fun z : ℤ => (z : ℝ)) hsum
  push_cast at hsumR
  have hcast : (corridorLowerAhSum Q r h lower T : ℝ) =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T := by
    exact hsumR
  rw [hcast]
  have hterm : ∀ subset ∈ rosserTruncatedSubsets Q r,
      (-1 : ℝ) ^ subset.card *
          ((T : ℝ) / (h * (∏ q ∈ subset, q) : ℕ)) - 1 ≤
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T := by
    intro subset hsubset
    have hsubQ : subset ⊆ Q := by
      exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
    have herr := corridorSubsetMultipleCountWith_error
      hsubQ hprime hcop hh hlower T
    rw [abs_le] at herr
    rcases Nat.even_or_odd subset.card with heven | hodd
    · rw [heven.neg_one_pow]
      norm_num at herr ⊢
      linarith
    · rw [hodd.neg_one_pow]
      norm_num at herr ⊢
      linarith
  calc
    (T : ℝ) / h * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        ((-1 : ℝ) ^ subset.card *
          ((T : ℝ) / (h * (∏ q ∈ subset, q) : ℕ)) - 1) := by
      unfold corridorTruncatedEulerMain
      rw [Finset.mul_sum]
      have hones : ((rosserTruncatedSubsets Q r).card : ℝ) =
          ∑ _subset ∈ rosserTruncatedSubsets Q r, (1 : ℝ) := by simp
      rw [hones, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hprodPos : (0 : ℝ) < ((∏ q ∈ subset, q) : ℕ) := by
        have hsubQ : subset ⊆ Q :=
          (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
        exact_mod_cast Finset.prod_pos (fun q hq => (hprime q (hsubQ hq)).pos)
      rw [Nat.cast_mul]
      field_simp [show (h : ℝ) ≠ 0 by exact_mod_cast hh.ne', hprodPos.ne']
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro subset hsubset
      exact hterm subset hsubset

theorem corridorUpperAh_le_main_add_card
    {h lower : ℕ} (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q)
    (r : ℕ) (hh : 0 < h) (hlower : 0 < lower) (T : ℕ) :
    (corridorUpperAhSum Q r h lower T : ℝ) ≤
      (T : ℝ) / h * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
  classical
  have hsum := corridorUpperAhSum_eq_subset_multiple_sum Q r h lower T
  have hsumR := congrArg (fun z : ℤ => (z : ℝ)) hsum
  push_cast at hsumR
  have hcast : (corridorUpperAhSum Q r h lower T : ℝ) =
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T := hsumR
  rw [hcast]
  have hterm : ∀ subset ∈ corridorEvenTruncatedSubsets Q r,
      (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T ≤
        (-1 : ℝ) ^ subset.card *
          ((T : ℝ) / (h * (∏ q ∈ subset, q) : ℕ)) + 1 := by
    intro subset hsubset
    have hsubQ : subset ⊆ Q := by
      exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
    have herr := corridorSubsetMultipleCountWith_error
      hsubQ hprime hcop hh hlower T
    rw [abs_le] at herr
    rcases Nat.even_or_odd subset.card with heven | hodd
    · rw [heven.neg_one_pow]
      norm_num at herr ⊢
      linarith
    · rw [hodd.neg_one_pow]
      norm_num at herr ⊢
      linarith
  calc
    (∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCountWith h subset lower T) ≤
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        ((-1 : ℝ) ^ subset.card *
          ((T : ℝ) / (h * (∏ q ∈ subset, q) : ℕ)) + 1) := by
      apply Finset.sum_le_sum
      intro subset hsubset
      exact hterm subset hsubset
    _ = (T : ℝ) / h * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
      unfold corridorEvenTruncatedEulerMain
      rw [Finset.mul_sum]
      have hones : ((corridorEvenTruncatedSubsets Q r).card : ℝ) =
          ∑ _subset ∈ corridorEvenTruncatedSubsets Q r, (1 : ℝ) := by simp
      rw [hones, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hprodPos : (0 : ℝ) < ((∏ q ∈ subset, q) : ℕ) := by
        have hsubQ : subset ⊆ Q :=
          (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
        exact_mod_cast Finset.prod_pos (fun q hq => (hprime q (hsubQ hq)).pos)
      rw [Nat.cast_mul]
      field_simp [show (h : ℝ) ≠ 0 by exact_mod_cast hh.ne', hprodPos.ne']

theorem corridorAh_lower_bound
    {h lower : ℕ} (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q)
    (r : ℕ) (hh : 0 < h) (hlower : 0 < lower) (T : ℕ) :
    (T : ℝ) / h * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card ≤ corridorAh Q h lower T := by
  exact (corridorLowerAh_main_sub_card_le Q hprime hcop r hh hlower T).trans
    (by exact_mod_cast corridorLowerAhSum_le_card Q r h lower T)

theorem corridorAh_upper_bound
    {h lower : ℕ} (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hcop : ∀ q ∈ Q, Nat.Coprime h q)
    (r : ℕ) (hh : 0 < h) (hlower : 0 < lower) (T : ℕ) :
    (corridorAh Q h lower T : ℝ) ≤
      (T : ℝ) / h * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
  have hcard : (corridorAh Q h lower T : ℝ) ≤
      (corridorUpperAhSum Q r h lower T : ℝ) := by
    exact_mod_cast corridorAh_card_le_UpperAhSum Q r h lower T
  exact hcard.trans
    (corridorUpperAh_le_main_add_card Q hprime hcop r hh hlower T)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorMediumPrime -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open scoped BigOperators

/-- The paper's literal medium-prime interval `z < q ≤ 2z`.  The strict
prime pool supplies only a finite enumeration envelope; the filter retains
both displayed real endpoints exactly. -/
def mediumPrimePool (N : ℝ) : Finset ℕ :=
  (iwaniecStrictPrimePool (2 * z N + 1)).filter fun q =>
    z N < (q : ℝ) ∧ (q : ℝ) ≤ 2 * z N

@[simp]
theorem mem_mediumPrimePool {N : ℝ} {q : ℕ} :
    q ∈ mediumPrimePool N ↔
      q.Prime ∧ z N < (q : ℝ) ∧ (q : ℝ) ≤ 2 * z N := by
  simp only [mediumPrimePool, Finset.mem_filter, mem_iwaniecStrictPrimePool]
  constructor
  · rintro ⟨⟨hq, _⟩, hlow, hupp⟩
    exact ⟨hq, hlow, hupp⟩
  · rintro ⟨hq, hlow, hupp⟩
    exact ⟨⟨hq, lt_of_le_of_lt hupp (lt_add_one _)⟩, hlow, hupp⟩

theorem prime_of_mem_mediumPrimePool {N : ℝ} {q : ℕ}
    (hq : q ∈ mediumPrimePool N) : q.Prime :=
  (mem_mediumPrimePool.mp hq).1

theorem mediumPrimePool_disjoint_smallPrimePool (N : ℝ) :
    Disjoint (mediumPrimePool N) (smallPrimePool N) := by
  rw [Finset.disjoint_left]
  intro q hqMedium hqSmall
  have hlow := (mem_mediumPrimePool.mp hqMedium).2.1
  have hupp := (mem_smallPrimePool.mp hqSmall).2
  linarith

theorem mediumPrime_coprime_smallPrime
    {N : ℝ} {q p : ℕ} (hq : q ∈ mediumPrimePool N)
    (hp : p ∈ smallPrimePool N) : Nat.Coprime q p := by
  apply (Nat.coprime_primes (prime_of_mem_mediumPrimePool hq)
    (mem_smallPrimePool.mp hp).1).mpr
  intro heq
  have hlow := (mem_mediumPrimePool.mp hq).2.1
  have hupp := (mem_smallPrimePool.mp hp).2
  subst p
  linarith

theorem mediumPrime_coprime_smallPool
    {N : ℝ} {q : ℕ} (hq : q ∈ mediumPrimePool N) :
    ∀ p ∈ smallPrimePool N, Nat.Coprime q p := by
  intro p hp
  exact mediumPrime_coprime_smallPrime hq hp

theorem mediumPrimeProduct_coprime_smallPool
    {N : ℝ} {q q' : ℕ} (hq : q ∈ mediumPrimePool N)
    (hq' : q' ∈ mediumPrimePool N) :
    ∀ p ∈ smallPrimePool N, Nat.Coprime (q * q') p := by
  intro p hp
  exact (mediumPrime_coprime_smallPrime hq hp).mul_left
    (mediumPrime_coprime_smallPrime hq' hp)

theorem mediumPrimeSubsetProduct_coprime_smallPool
    {N : ℝ} {subset : Finset ℕ} (hsubset : subset ⊆ mediumPrimePool N) :
    ∀ p ∈ smallPrimePool N,
      Nat.Coprime (∏ q ∈ subset, q) p := by
  intro p hp
  exact (corridor_h_coprime_subsetProduct hsubset
    (fun q hq => (mediumPrime_coprime_smallPrime hq hp).symm)).symm

theorem mediumPrimePool_pair_product_pos
    {N : ℝ} {q q' : ℕ} (hq : q ∈ mediumPrimePool N)
    (hq' : q' ∈ mediumPrimePool N) : 0 < q * q' :=
  Nat.mul_pos (prime_of_mem_mediumPrimePool hq).pos
    (prime_of_mem_mediumPrimePool hq').pos

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorMediumBonferroni -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

noncomputable def corridorMediumWitnessCandidates
    (small medium : Finset ℕ) (lower T : ℕ) : Finset ℕ := by
  classical
  exact (corridorInterval lower T).filter fun n =>
    corridorAvoidsPrimeState small n ∧ ∃ q ∈ medium, q ∣ n

noncomputable def corridorMediumFirstMoment
    (small medium : Finset ℕ) (lower T : ℕ) : ℤ :=
  ∑ q ∈ medium, corridorAh small q lower T

noncomputable def corridorMediumSecondMoment
    (small medium : Finset ℕ) (lower T : ℕ) : ℤ :=
  ∑ pair ∈ medium.powersetCard 2,
    corridorAh small (∏ q ∈ pair, q) lower T

noncomputable def corridorMediumNonzeroIndicator
    (medium : Finset ℕ) (n : ℕ) : ℤ := by
  classical
  exact if (corridorActivePrimeFactors medium n).card = 0 then 0 else 1

noncomputable def corridorDividingPairs
    (medium : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (medium.powersetCard 2).filter fun pair =>
    corridorSubsetDivides pair n

theorem natCast_sub_choose_two_le_nonzeroIndicator (m : ℕ) :
    (m : ℤ) - (m.choose 2 : ℤ) ≤ if m = 0 then 0 else 1 := by
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hm1 : m = 1
  · simp [hm1]
  have hm2 : 2 ≤ m := by omega
  have hchoose : m ≤ m.choose 2 + 1 := by
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm : m = 0
        · omega
        rw [Nat.choose_succ_succ]
        simp
  simp [hm0]
  have hchoose' : m ≤ 1 + m.choose 2 := by omega
  exact_mod_cast hchoose'

theorem corridorMediumFirstMoment_eq_active_sum
    (small medium : Finset ℕ) (lower T : ℕ) :
    corridorMediumFirstMoment small medium lower T =
      ∑ n ∈ corridorInterval lower T,
        corridorAvoidsIndicator small n *
          ((corridorActivePrimeFactors medium n).card : ℤ) := by
  classical
  unfold corridorMediumFirstMoment corridorAh
  simp_rw [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases havoid : corridorAvoidsPrimeState small n
  · simp only [havoid, and_true]
    rw [show corridorAvoidsIndicator small n = 1 by
      simp [corridorAvoidsIndicator, havoid], one_mul]
    unfold corridorActivePrimeFactors
    rw [Finset.card_filter, Nat.cast_sum]
  · simp [havoid, corridorAvoidsIndicator]

theorem corridor_pairSubsets_filter_eq_active_powersetCard
    (medium : Finset ℕ) (n : ℕ) :
    corridorDividingPairs medium n =
        (corridorActivePrimeFactors medium n).powersetCard 2 := by
  classical
  ext pair
  unfold corridorDividingPairs
  erw [Finset.mem_filter]
  simp only [Finset.mem_filter,
    Finset.mem_powersetCard, corridorActivePrimeFactors,
    corridorSubsetDivides]
  constructor
  · rintro ⟨⟨hpair, hcard⟩, hdiv⟩
    refine ⟨?_, hcard⟩
    intro q hq
    exact Finset.mem_filter.mpr ⟨hpair hq, hdiv q hq⟩
  · rintro ⟨hpair, hcard⟩
    refine ⟨⟨?_, hcard⟩, ?_⟩
    · intro q hq
      exact (Finset.mem_filter.mp (hpair hq)).1
    · intro q hq
      exact (Finset.mem_filter.mp (hpair hq)).2

theorem corridorMediumSecondMoment_eq_active_choose_sum
    (small medium : Finset ℕ)
    (hprime : ∀ q ∈ medium, q.Prime) (lower T : ℕ) :
    corridorMediumSecondMoment small medium lower T =
      ∑ n ∈ corridorInterval lower T,
        corridorAvoidsIndicator small n *
          ((corridorActivePrimeFactors medium n).card.choose 2 : ℤ) := by
  classical
  unfold corridorMediumSecondMoment corridorAh
  simp_rw [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases havoid : corridorAvoidsPrimeState small n
  · simp only [havoid, and_true]
    rw [show corridorAvoidsIndicator small n = 1 by
      simp [corridorAvoidsIndicator, havoid], one_mul]
    rw [← Finset.card_powersetCard,
      ← corridor_pairSubsets_filter_eq_active_powersetCard medium n]
    unfold corridorDividingPairs
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro pair hpair
    have hsubset : pair ⊆ medium := (Finset.mem_powersetCard.mp hpair).1
    rw [corridorSubsetDivides_iff_prod_dvd hsubset hprime]
    by_cases hdiv : (∏ q ∈ pair, q) ∣ n <;> simp [hdiv]
  · simp [havoid, corridorAvoidsIndicator]

theorem corridorMediumWitnessCandidates_card_eq_indicator_sum
    (small medium : Finset ℕ) (lower T : ℕ) :
    ((corridorMediumWitnessCandidates small medium lower T).card : ℤ) =
      ∑ n ∈ corridorInterval lower T,
        corridorAvoidsIndicator small n *
          corridorMediumNonzeroIndicator medium n := by
  classical
  unfold corridorMediumWitnessCandidates
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hactive : (corridorActivePrimeFactors medium n).card = 0
  · have hnone : ¬∃ q ∈ medium, q ∣ n := by
      intro hex
      rcases hex with ⟨q, hq, hdiv⟩
      have : q ∈ corridorActivePrimeFactors medium n := by
        simp [corridorActivePrimeFactors, hq, hdiv]
      have hempty := Finset.card_eq_zero.mp hactive
      simpa [hempty] using this
    simp [hactive, hnone, corridorMediumNonzeroIndicator]
  · have hsome : ∃ q ∈ medium, q ∣ n := by
      have hne : (corridorActivePrimeFactors medium n).Nonempty :=
        Finset.card_ne_zero.mp hactive
      obtain ⟨q, hq⟩ := hne
      exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    by_cases havoid : corridorAvoidsPrimeState small n <;>
      simp [hactive, hsome, havoid, corridorAvoidsIndicator,
        corridorMediumNonzeroIndicator]

/-- The paper's two-term inclusion-exclusion step, indexed by literal
unordered two-element subsets of the medium-prime pool. -/
theorem corridorMedium_two_term_bonferroni
    (small medium : Finset ℕ)
    (hprime : ∀ q ∈ medium, q.Prime) (lower T : ℕ) :
    corridorMediumFirstMoment small medium lower T -
        corridorMediumSecondMoment small medium lower T ≤
      (corridorMediumWitnessCandidates small medium lower T).card := by
  rw [corridorMediumFirstMoment_eq_active_sum,
    corridorMediumSecondMoment_eq_active_choose_sum small medium hprime,
    corridorMediumWitnessCandidates_card_eq_indicator_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n hn
  by_cases havoid : corridorAvoidsPrimeState small n
  · rw [show corridorAvoidsIndicator small n = 1 by
      simp [corridorAvoidsIndicator, havoid]]
    simp only [one_mul]
    unfold corridorMediumNonzeroIndicator
    exact natCast_sub_choose_two_le_nonzeroIndicator _
  · rw [show corridorAvoidsIndicator small n = 0 by
      simp [corridorAvoidsIndicator, havoid]]
    simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorMediumMomentBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open scoped BigOperators

def mediumPrimeReciprocalMass (N : ℝ) : ℝ :=
  ∑ q ∈ mediumPrimePool N, (q : ℝ)⁻¹

def mediumPrimePairReciprocalMass (N : ℝ) : ℝ :=
  ∑ pair ∈ (mediumPrimePool N).powersetCard 2,
    (((∏ q ∈ pair, q) : ℕ) : ℝ)⁻¹

theorem mediumPrimePairReciprocalMass_eq_elementary (N : ℝ) :
    mediumPrimePairReciprocalMass N =
      corridorElementaryMass (mediumPrimePool N) 2 := by
  unfold mediumPrimePairReciprocalMass corridorElementaryMass
  apply Finset.sum_congr rfl
  intro pair hpair
  rw [one_div]

theorem mediumPrimePairReciprocalMass_le_half_square (N : ℝ) :
    mediumPrimePairReciprocalMass N ≤
      mediumPrimeReciprocalMass N ^ 2 / 2 := by
  rw [mediumPrimePairReciprocalMass_eq_elementary]
  have h := corridorElementaryMass_le_factorialTerm (mediumPrimePool N) 2
  simpa [mediumPrimeReciprocalMass, corridorPrimeReciprocalMass] using h

theorem smallPrimePool_all_prime (N : ℝ) :
    ∀ p ∈ smallPrimePool N, p.Prime := by
  intro p hp
  exact (mem_smallPrimePool.mp hp).1

theorem mediumPrimePool_all_prime (N : ℝ) :
    ∀ q ∈ mediumPrimePool N, q.Prime := by
  intro q hq
  exact prime_of_mem_mediumPrimePool hq

theorem corridorMediumFirstMoment_lower
    {N : ℝ} {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    (T : ℝ) * corridorTruncatedEulerMain
          (smallPrimePool N) (bonferroniRank N) *
          mediumPrimeReciprocalMass N -
        ((mediumPrimePool N).card : ℝ) *
          ((rosserTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card : ℝ) ≤
      (corridorMediumFirstMoment (smallPrimePool N)
        (mediumPrimePool N) lower T : ℝ) := by
  classical
  have hterm : ∀ q ∈ mediumPrimePool N,
      (T : ℝ) / q * corridorTruncatedEulerMain
            (smallPrimePool N) (bonferroniRank N) -
          (rosserTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card ≤
        corridorAh (smallPrimePool N) q lower T := by
    intro q hq
    exact corridorAh_lower_bound (smallPrimePool N)
      (smallPrimePool_all_prime N)
      (mediumPrime_coprime_smallPool hq)
      (bonferroniRank N) (prime_of_mem_mediumPrimePool hq).pos
      hlower T
  calc
    (T : ℝ) * corridorTruncatedEulerMain
          (smallPrimePool N) (bonferroniRank N) *
          mediumPrimeReciprocalMass N -
        ((mediumPrimePool N).card : ℝ) *
          ((rosserTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card : ℝ) =
      ∑ q ∈ mediumPrimePool N,
        ((T : ℝ) / q * corridorTruncatedEulerMain
            (smallPrimePool N) (bonferroniRank N) -
          (rosserTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card) := by
      unfold mediumPrimeReciprocalMass
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply congrArg₂ (· - ·)
      · apply Finset.sum_congr rfl
        intro q hq
        rw [div_eq_mul_inv]
        ring
      · ring
    _ ≤ ∑ q ∈ mediumPrimePool N,
        (corridorAh (smallPrimePool N) q lower T : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q hq
    _ = (corridorMediumFirstMoment (smallPrimePool N)
          (mediumPrimePool N) lower T : ℝ) := by
      unfold corridorMediumFirstMoment
      push_cast
      rfl

theorem corridorMediumSecondMoment_upper
    {N : ℝ} {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    (corridorMediumSecondMoment (smallPrimePool N)
        (mediumPrimePool N) lower T : ℝ) ≤
      (T : ℝ) * corridorEvenTruncatedEulerMain
          (smallPrimePool N) (bonferroniRank N) *
          mediumPrimePairReciprocalMass N +
        (((mediumPrimePool N).powersetCard 2).card : ℝ) *
          ((corridorEvenTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card : ℝ) := by
  classical
  have hterm : ∀ pair ∈ (mediumPrimePool N).powersetCard 2,
      (corridorAh (smallPrimePool N) (∏ q ∈ pair, q) lower T : ℝ) ≤
        (T : ℝ) / (∏ q ∈ pair, q) *
            corridorEvenTruncatedEulerMain
              (smallPrimePool N) (bonferroniRank N) +
          (corridorEvenTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card := by
    intro pair hpair
    have hsubset : pair ⊆ mediumPrimePool N :=
      (Finset.mem_powersetCard.mp hpair).1
    have hprodPos : 0 < ∏ q ∈ pair, q :=
      Finset.prod_pos fun q hq =>
        (prime_of_mem_mediumPrimePool (hsubset hq)).pos
    exact corridorAh_upper_bound (smallPrimePool N)
      (smallPrimePool_all_prime N)
      (mediumPrimeSubsetProduct_coprime_smallPool hsubset)
      (bonferroniRank N) hprodPos hlower T
  calc
    (corridorMediumSecondMoment (smallPrimePool N)
        (mediumPrimePool N) lower T : ℝ) =
      ∑ pair ∈ (mediumPrimePool N).powersetCard 2,
        (corridorAh (smallPrimePool N) (∏ q ∈ pair, q) lower T : ℝ) := by
      unfold corridorMediumSecondMoment
      push_cast
      rfl
    _ ≤ ∑ pair ∈ (mediumPrimePool N).powersetCard 2,
        ((T : ℝ) / (∏ q ∈ pair, q) *
            corridorEvenTruncatedEulerMain
              (smallPrimePool N) (bonferroniRank N) +
          (corridorEvenTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card) := by
      apply Finset.sum_le_sum
      intro pair hpair
      exact hterm pair hpair
    _ = (T : ℝ) * corridorEvenTruncatedEulerMain
          (smallPrimePool N) (bonferroniRank N) *
          mediumPrimePairReciprocalMass N +
        (((mediumPrimePool N).powersetCard 2).card : ℝ) *
          ((corridorEvenTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card : ℝ) := by
      unfold mediumPrimePairReciprocalMass
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro pair hpair
        push_cast
        rw [div_eq_mul_inv]
        ring
      · ring

/-- The finite quantitative core of the paper's rough-composite lemma after
substituting the `A_q` lower bounds and `A_{qq'}` upper bounds. -/
theorem corridorMediumCandidates_finite_lower
    {N : ℝ} {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    (T : ℝ) * corridorTruncatedEulerMain
          (smallPrimePool N) (bonferroniRank N) *
          mediumPrimeReciprocalMass N -
        ((mediumPrimePool N).card : ℝ) *
          ((rosserTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card : ℝ) -
        ((T : ℝ) * corridorEvenTruncatedEulerMain
            (smallPrimePool N) (bonferroniRank N) *
            mediumPrimePairReciprocalMass N +
          (((mediumPrimePool N).powersetCard 2).card : ℝ) *
            ((corridorEvenTruncatedSubsets
              (smallPrimePool N) (bonferroniRank N)).card : ℝ)) ≤
      ((corridorMediumWitnessCandidates (smallPrimePool N)
        (mediumPrimePool N) lower T).card : ℝ) := by
  have hfirst := corridorMediumFirstMoment_lower (N := N) hlower T
  have hsecond := corridorMediumSecondMoment_upper (N := N) hlower T
  have hbonf :
      (corridorMediumFirstMoment (smallPrimePool N)
          (mediumPrimePool N) lower T : ℝ) -
        (corridorMediumSecondMoment (smallPrimePool N)
          (mediumPrimePool N) lower T : ℝ) ≤
        ((corridorMediumWitnessCandidates (smallPrimePool N)
          (mediumPrimePool N) lower T).card : ℝ) := by
    exact_mod_cast corridorMedium_two_term_bonferroni
      (smallPrimePool N) (mediumPrimePool N)
      (mediumPrimePool_all_prime N) lower T
  linarith

theorem smallPrimePool_eulerProduct_nonneg (N : ℝ) :
    0 ≤ corridorEulerProduct (smallPrimePool N) := by
  unfold corridorEulerProduct
  apply Finset.prod_nonneg
  intro p hp
  simpa [one_div] using (Erdos696.Mertens.one_sub_inv_prime_pos p
    (smallPrimePool_all_prime N p hp)).le

/-- The growing Bonferroni error is now inserted into the finite medium-prime
count.  This is the paper's main expression `TV(S-S²/2)`, with the two
coefficient errors retained explicitly and with all finite divisor-term
remainders still visible. -/
theorem eventually_corridorMediumCandidates_main_lower :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (lower T : ℕ), 0 < lower →
      (T : ℝ) *
          (corridorEulerProduct (smallPrimePool N) - (ell N)⁻¹ ^ 200) *
          mediumPrimeReciprocalMass N -
        ((mediumPrimePool N).card : ℝ) *
          ((rosserTruncatedSubsets
            (smallPrimePool N) (bonferroniRank N)).card : ℝ) -
        ((T : ℝ) *
            (corridorEulerProduct (smallPrimePool N) + (ell N)⁻¹ ^ 200) *
            (mediumPrimeReciprocalMass N ^ 2 / 2) +
          (((mediumPrimePool N).powersetCard 2).card : ℝ) *
            ((corridorEvenTruncatedSubsets
              (smallPrimePool N) (bonferroniRank N)).card : ℝ)) ≤
      ((corridorMediumWitnessCandidates (smallPrimePool N)
        (mediumPrimePool N) lower T).card : ℝ) := by
  filter_upwards [eventually_large_domain,
    eventually_smallPrimePool_tail_le_ell_inv_pow] with N hdom htail
  intro lower T hlower
  let V := corridorEulerProduct (smallPrimePool N)
  let eps := (ell N)⁻¹ ^ 200
  let S := mediumPrimeReciprocalMass N
  let P := mediumPrimePairReciprocalMass N
  let oddMain := corridorTruncatedEulerMain
    (smallPrimePool N) (bonferroniRank N)
  let evenMain := corridorEvenTruncatedEulerMain
    (smallPrimePool N) (bonferroniRank N)
  have hoddErr := corridor_truncatedEulerMain_error_le_tailMass
    (smallPrimePool N) (smallPrimePool_all_prime N) (bonferroniRank N)
  have hevenErr := corridor_evenTruncatedEulerMain_error_le_tailMass
    (smallPrimePool N) (smallPrimePool_all_prime N) (bonferroniRank N)
  have hevenTail :
      corridorPowersetTailMass (smallPrimePool N)
          (2 * bonferroniRank N + 1) ≤ (ell N)⁻¹ ^ 200 :=
    (corridorPowersetTailMass_antitone (smallPrimePool N)
      (Nat.le_succ (2 * bonferroniRank N))).trans htail
  rw [abs_le] at hoddErr hevenErr
  have hodd : V - eps ≤ oddMain := by
    dsimp [V, eps, oddMain]
    linarith
  have heven : evenMain ≤ V + eps := by
    dsimp [V, eps, evenMain]
    linarith
  have hS : 0 ≤ S := by
    dsimp [S, mediumPrimeReciprocalMass]
    positivity
  have hP : 0 ≤ P := by
    dsimp [P, mediumPrimePairReciprocalMass]
    positivity
  have heps : 0 ≤ eps := by
    dsimp [eps]
    positivity
  have hV : 0 ≤ V := by
    dsimp [V]
    exact smallPrimePool_eulerProduct_nonneg N
  have hpair : P ≤ S ^ 2 / 2 := by
    dsimp [P, S]
    exact mediumPrimePairReciprocalMass_le_half_square N
  have hfirstMain : (T : ℝ) * (V - eps) * S ≤
      (T : ℝ) * oddMain * S := by
    have hcoef : 0 ≤ (T : ℝ) * S := mul_nonneg (Nat.cast_nonneg T) hS
    nlinarith [mul_le_mul_of_nonneg_left hodd hcoef]
  have hsecondMain : (T : ℝ) * evenMain * P ≤
      (T : ℝ) * (V + eps) * (S ^ 2 / 2) := by
    have hcoef₁ : 0 ≤ (T : ℝ) * P := mul_nonneg (Nat.cast_nonneg T) hP
    have hstep₁ := mul_le_mul_of_nonneg_left heven hcoef₁
    have hcoef₂ : 0 ≤ (T : ℝ) * (V + eps) :=
      mul_nonneg (Nat.cast_nonneg T) (add_nonneg hV heps)
    have hstep₂ := mul_le_mul_of_nonneg_left hpair hcoef₂
    nlinarith
  have hfinite := corridorMediumCandidates_finite_lower
    (N := N) hlower T
  dsimp [V, eps, S, P, oddMain, evenMain] at hfirstMain hsecondMain
  linarith

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.TaoCorputFiniteSums -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoCorputInterval (a : Int) (N : Nat) : Finset Int := Finset.Ico a (a + N)

def taoCorputPadding (a : Int) (N H : Nat) : Finset Int := Finset.Ico (a - H) (a + N)

def taoCorputSum (z : Int → Complex) (a : Int) (N : Nat) : Complex :=
  ∑ n ∈ taoCorputInterval a N, z n

def taoCorputCorrelation (z : Int → Complex) (a : Int) (N h : Nat) : Complex :=
  ∑ n ∈ taoCorputInterval a N, z (n + h) * star (z n)

theorem taoCorputInterval_card (a : Int) (N : Nat) : (taoCorputInterval a N).card = N := by
  simp [taoCorputInterval]

theorem taoCorputPadding_card (a : Int) (N H : Nat) : (taoCorputPadding a N H).card = N + H := by
  simp only [taoCorputPadding, Int.card_Ico]
  omega

/-- Exact translation of a zero-extended interval sum into the source's
padded averaging interval. The support condition is consumed on both sides. -/
theorem taoCorput_shift_sum {M : Type*} [AddCommMonoid M] (z : Int → M)
    (a : Int) (N H : Nat) {h : Int} (hh0 : 0 ≤ h) (hhH : h ≤ H)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (∑ n ∈ taoCorputPadding a N H, z (n + h)) = ∑ n ∈ taoCorputInterval a N, z n := by
  classical
  apply Finset.sum_bij_ne_zero (fun n _hn _hz => n + h)
  · intro n _hn hnz
    by_contra hn
    exact hnz (hz (n + h) hn)
  · intro n₁ _h₁ _hz₁ n₂ _h₂ _hz₂ heq
    omega
  · intro m hm hmz
    have hmI : a ≤ m ∧ m < a + N := Finset.mem_Ico.mp hm
    have hn : m - h ∈ taoCorputPadding a N H := by
      apply Finset.mem_Ico.mpr
      constructor <;> omega
    refine ⟨m - h, hn, ?_, by omega⟩
    simpa only [sub_add_cancel] using hmz
  · intro n _hn _hnz
    rfl

theorem taoCorput_complex_cauchy {ι : Type*} (s : Finset ι) (z : ι → Complex) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : Real) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have hn := norm_sum_le s z
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1 : Real)) (fun i => ‖z i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  exact hsq.trans hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputGram -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorput_norm_add_sq (z w : Complex) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (w * star z).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem taoCorput_cross_sum (z : Complex) {ι : Type*} (s : Finset ι) (v : ι → Complex) :
    (z * star (∑ i ∈ s, v i)).re = ∑ i ∈ s, (z * star (v i)).re := by
  have hs : star (∑ i ∈ s, v i) = ∑ i ∈ s, star (v i) := map_sum (starRingEnd Complex) v s
  rw [hs, Finset.mul_sum, Complex.re_sum]

/-- The source diagonal/off-diagonal decomposition, before applying a
triangle inequality to any correlation sum. -/
theorem taoCorput_norm_sum_sq (H : Nat) (v : Nat → Complex) :
    ‖∑ h ∈ Finset.Icc 1 H, v h‖ ^ 2 =
      (∑ h ∈ Finset.Icc 1 H, ‖v h‖ ^ 2) +
      2 * ∑ j ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Ico 1 j, (v j * star (v i)).re := by
  induction H with
  | zero => simp
  | succ H ih =>
      have hset : Finset.Ico 1 (H + 1) = Finset.Icc 1 H := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [Finset.sum_Icc_succ_top (by omega), taoCorput_norm_add_sq, ih,
        Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        hset, taoCorput_cross_sum]
      ring

theorem taoCorput_row_energy (R : Finset Int) (H : Nat) (z : Int → Nat → Complex) :
    (∑ n ∈ R, ‖∑ h ∈ Finset.Icc 1 H, z n h‖ ^ 2) =
      (∑ h ∈ Finset.Icc 1 H, ∑ n ∈ R, ‖z n h‖ ^ 2) +
      2 * ∑ j ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Ico 1 j,
        (∑ n ∈ R, z n j * star (z n i)).re := by
  simp_rw [taoCorput_norm_sum_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · exact Finset.sum_comm
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _hi
    exact (Complex.re_sum R _).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputAveraging -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The H-fold averaged shift sum equals exactly H times the original
sum; the enlarged integer interval contains only proved zero padding. -/
theorem taoCorput_shift_average (z : Int → Complex) (a : Int) (N H : Nat)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (∑ n ∈ taoCorputPadding a N H, ∑ h ∈ Finset.Icc 1 H, z (n + h)) = (H : Complex) * taoCorputSum z a N := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ h ∈ Finset.Icc 1 H, taoCorputSum z a N := by
      apply Finset.sum_congr rfl
      intro h hh
      exact taoCorput_shift_sum z a N H (Nat.cast_nonneg h) (by exact_mod_cast (Finset.mem_Icc.mp hh).2) hz
    _ = _ := by simp [nsmul_eq_mul]

theorem taoCorput_shift_diagonal (z : Int → Complex) (a : Int) (N H : Nat)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (∑ h ∈ Finset.Icc 1 H, ∑ n ∈ taoCorputPadding a N H, ‖z (n + h)‖ ^ 2) =
      (H : Real) * ∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2 := by
  calc
    _ = ∑ h ∈ Finset.Icc 1 H, ∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro h hh
      apply taoCorput_shift_sum (fun n => ‖z n‖ ^ 2) a N H (Nat.cast_nonneg h)
        (by exact_mod_cast (Finset.mem_Icc.mp hh).2)
      intro n hn
      rw [hz n hn, norm_zero, zero_pow (by decide : (2 : Nat) ≠ 0)]
    _ = _ := by simp [nsmul_eq_mul]

theorem taoCorput_shift_cauchy (z : Int → Complex) (a : Int) (N H : Nat)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (H : Real) ^ 2 * ‖taoCorputSum z a N‖ ^ 2 ≤
      ((N : Real) + H) * ∑ n ∈ taoCorputPadding a N H, ‖∑ h ∈ Finset.Icc 1 H, z (n + h)‖ ^ 2 := by
  have h := taoCorput_complex_cauchy (taoCorputPadding a N H) (fun n => ∑ h ∈ Finset.Icc 1 H, z (n + h))
  rw [taoCorput_shift_average z a N H hz, taoCorputPadding_card] at h
  simpa only [Complex.norm_mul, Complex.norm_natCast, mul_pow, Nat.cast_add] using h

/-- Reindex an off-diagonal term into its actual difference correlation.
Neither member of the shifted overlap is discarded. -/
theorem taoCorput_shift_correlation (z : Int → Complex) (a : Int) (N H : Nat)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0)
    {i j : Nat} (hi : i ∈ Finset.Icc 1 H) (hij : i ≤ j) :
    (∑ n ∈ taoCorputPadding a N H, z (n + j) * star (z (n + i))) =
      taoCorputCorrelation z a N (j - i) := by
  let g : Int → Complex := fun m => z (m + (j - i : Nat)) * star (z m)
  have hg : ∀ n, n ∉ taoCorputInterval a N → g n = 0 := by
    intro n hn
    dsimp [g]
    simp only [hz n hn, map_zero, mul_zero]
  have h := taoCorput_shift_sum g a N H (h := (i : Int)) (Nat.cast_nonneg i)
    (by exact_mod_cast (Finset.mem_Icc.mp hi).2) hg
  change (∑ n ∈ taoCorputPadding a N H, z (n + j) * star (z (n + i))) = ∑ n ∈ taoCorputInterval a N, g n
  rw [← h]
  apply Finset.sum_congr rfl
  intro n _hn
  dsimp [g]
  rw [Nat.cast_sub hij]
  congr 2
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputDifferenceCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorput_difference_row (F : Nat → Real) (j : Nat) :
    (∑ i ∈ Finset.Ico 1 j, F (j - i)) = ∑ h ∈ Finset.Icc 1 (j - 1), F h := by
  apply Finset.sum_bij (fun i _hi => j - i)
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro i hi k hk heq
    have hi' := Finset.mem_Ico.mp hi
    have hk' := Finset.mem_Ico.mp hk
    omega
  · intro h hh
    have hh' := Finset.mem_Icc.mp hh
    refine ⟨j - h, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _hi
    rfl

/-- Each positive difference is counted at most H times in the source
off-diagonal sum; the diagonal is not included in this estimate. -/
theorem taoCorput_difference_count_bound (F : Nat → Real) (H : Nat) (hF : ∀ h, 0 ≤ F h) :
    (∑ j ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Ico 1 j, F (j - i)) ≤
      (H : Real) * ∑ h ∈ Finset.Icc 1 H, F h := by
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 H, ∑ h ∈ Finset.Icc 1 H, F h := by
      apply Finset.sum_le_sum
      intro j hj
      rw [taoCorput_difference_row]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro h hh
        have hj' := Finset.mem_Icc.mp hj
        have hh' := Finset.mem_Icc.mp hh
        apply Finset.mem_Icc.mpr
        constructor <;> omega
      · intro h _hh _hnot
        exact hF h
    _ = _ := by simp [nsmul_eq_mul]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputEnergy -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorput_energy_identity (z : Int → Complex) (a : Int) (N H : Nat)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (∑ n ∈ taoCorputPadding a N H, ‖∑ h ∈ Finset.Icc 1 H, z (n + h)‖ ^ 2) =
      (H : Real) * (∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2) +
      2 * ∑ j ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Ico 1 j, (taoCorputCorrelation z a N (j - i)).re := by
  have h := taoCorput_row_energy (taoCorputPadding a N H) H (fun n h => z (n + h))
  rw [taoCorput_shift_diagonal z a N H hz] at h
  rw [h]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hiH : i ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩
  rw [taoCorput_shift_correlation z a N H hz hiH hi'.2.le]

theorem taoCorput_energy_bound (z : Int → Complex) (a : Int) (N H : Nat)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (∑ n ∈ taoCorputPadding a N H, ‖∑ h ∈ Finset.Icc 1 H, z (n + h)‖ ^ 2) ≤
      (H : Real) * ((∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) := by
  have hre : (∑ j ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Ico 1 j, (taoCorputCorrelation z a N (j - i)).re) ≤
      ∑ j ∈ Finset.Icc 1 H, ∑ i ∈ Finset.Ico 1 j, ‖taoCorputCorrelation z a N (j - i)‖ := by
    apply Finset.sum_le_sum
    intro j _hj
    apply Finset.sum_le_sum
    intro i _hi
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hcount := taoCorput_difference_count_bound (fun h => ‖taoCorputCorrelation z a N h‖) H (fun h => norm_nonneg _)
  rw [taoCorput_energy_identity z a N H hz]
  linarith

/-- Exact finite van der Corput energy inequality with the padding cost
N+H shown explicitly. No boundedness or phase assumption is hidden. -/
theorem taoCorput_vdc_scaled (z : Int → Complex) (a : Int) (N H : Nat) (hH : 0 < H)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0) :
    (H : Real) * ‖taoCorputSum z a N‖ ^ 2 ≤
      ((N : Real) + H) * ((∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) := by
  have hHreal : (0 : Real) < H := by exact_mod_cast hH
  have h := (taoCorput_shift_cauchy z a N H hz).trans
    (mul_le_mul_of_nonneg_left (taoCorput_energy_bound z a N H hz) (by positivity))
  apply le_of_mul_le_mul_left (a := (H : Real)) _ hHreal
  convert h using 1 <;> ring

theorem taoCorput_vdc_unit_scaled (z : Int → Complex) (a : Int) (N H : Nat) (hH : 0 < H) (hHN : H ≤ N)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0)
    (hunit : ∀ n ∈ taoCorputInterval a N, ‖z n‖ ≤ 1) :
    (H : Real) * ‖taoCorputSum z a N‖ ^ 2 ≤
      2 * (N : Real) * ((N : Real) + 2 * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) := by
  have hdiag : (∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2) ≤ (N : Real) := by
    calc
      _ ≤ ∑ _n ∈ taoCorputInterval a N, (1 : Real) := by
        apply Finset.sum_le_sum
        intro n hn
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hunit n hn) 2
      _ = _ := by simp [taoCorputInterval_card]
  have hcount : ((N : Real) + H) ≤ 2 * N := by exact_mod_cast (show N + H ≤ 2 * N by omega)
  have hsum : 0 ≤ ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖ := Finset.sum_nonneg (fun h _ => norm_nonneg _)
  calc
    _ ≤ ((N : Real) + H) * ((∑ n ∈ taoCorputInterval a N, ‖z n‖ ^ 2) +
        2 * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) := taoCorput_vdc_scaled z a N H hH hz
    _ ≤ ((N : Real) + H) * ((N : Real) + 2 * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) := by
      apply mul_le_mul_of_nonneg_left (add_le_add hdiag le_rfl) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputInequality -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorput_vdc_normalized_square (z : Int → Complex) (a : Int) (N H : Nat) (hH : 0 < H) (hHN : H ≤ N)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0)
    (hunit : ∀ n ∈ taoCorputInterval a N, ‖z n‖ ≤ 1) :
    (‖taoCorputSum z a N‖ / (N : Real)) ^ 2 ≤ 2 / (H : Real) +
      4 / ((H : Real) * N) * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖ := by
  have hHr : (0 : Real) < H := by exact_mod_cast hH
  have hNr : (0 : Real) < N := by exact_mod_cast (lt_of_lt_of_le hH hHN)
  have h := taoCorput_vdc_unit_scaled z a N H hH hHN hz hunit
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hNr)).mpr
  apply le_of_mul_le_mul_left (a := (H : Real)) _ hHr
  convert h using 1 <;> field_simp [hHr.ne', hNr.ne'] <;> ring

theorem taoCorput_vdc_normalized (z : Int → Complex) (a : Int) (N H : Nat) (hH : 0 < H) (hHN : H ≤ N)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0)
    (hunit : ∀ n ∈ taoCorputInterval a N, ‖z n‖ ≤ 1) :
    ‖taoCorputSum z a N‖ / (N : Real) ≤ Real.sqrt (2 / (H : Real)) +
      2 * Real.sqrt ((∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) / ((H : Real) * N)) := by
  have hHr : (0 : Real) < H := by exact_mod_cast hH
  have hNr : (0 : Real) < N := by exact_mod_cast (lt_of_lt_of_le hH hHN)
  let C := ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun h _ => norm_nonneg _)
  have h1 := Real.sq_sqrt (show 0 ≤ 2 / (H : Real) by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ C / ((H : Real) * N) by positivity)
  have hq := taoCorput_vdc_normalized_square z a N H hH hHN hz hunit
  change (‖taoCorputSum z a N‖ / (N : Real)) ^ 2 ≤ 2 / (H : Real) + 4 / ((H : Real) * N) * C at hq
  rw [show 4 / ((H : Real) * N) * C = 4 * (C / ((H : Real) * N)) by ring] at hq
  have hq0 : 0 ≤ ‖taoCorputSum z a N‖ / (N : Real) := div_nonneg (norm_nonneg _) hNr.le
  have hc := mul_nonneg (Real.sqrt_nonneg (2 / (H : Real))) (Real.sqrt_nonneg (C / ((H : Real) * N)))
  change ‖taoCorputSum z a N‖ / (N : Real) ≤ Real.sqrt (2 / (H : Real)) + 2 * Real.sqrt (C / ((H : Real) * N))
  nlinarith [Real.sqrt_nonneg (2 / (H : Real)), Real.sqrt_nonneg (C / ((H : Real) * N))]

theorem taoCorput_normalized_correlation_average (z : Int → Complex) (a : Int) (N H : Nat) :
    (∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖) / ((H : Real) * N) =
      (1 / (H : Real)) * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖ / (N : Real) := by
  rw [← Finset.sum_div]
  ring

/-- The source normalization of Proposition 7 with a concrete absolute
fixedValue 2, still for the actual zero-extended sequence. -/
theorem taoCorput_vdc_source_bound (z : Int → Complex) (a : Int) (N H : Nat) (hH : 0 < H) (hHN : H ≤ N)
    (hz : ∀ n, n ∉ taoCorputInterval a N → z n = 0)
    (hunit : ∀ n ∈ taoCorputInterval a N, ‖z n‖ ≤ 1) :
    ‖taoCorputSum z a N‖ / (N : Real) ≤ 2 * (1 / Real.sqrt (H : Real) +
      Real.sqrt ((1 / (H : Real)) * ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖ / (N : Real))) := by
  have hHr : (0 : Real) < H := by exact_mod_cast hH
  have hs := Real.sqrt_pos.mpr hHr
  have hfirst : Real.sqrt (2 / (H : Real)) ≤ 2 / Real.sqrt (H : Real) := by
    rw [Real.sqrt_div (by norm_num : (0 : Real) ≤ 2)]
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith [Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : Real)]
  have h := taoCorput_vdc_normalized z a N H hH hHN hz hunit
  rw [taoCorput_normalized_correlation_average] at h
  calc
    _ ≤ Real.sqrt (2 / (H : Real)) + 2 * Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖ / (N : Real)) := h
    _ ≤ 2 / Real.sqrt (H : Real) + 2 * Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖taoCorputCorrelation z a N h‖ / (N : Real)) := add_le_add hfirst le_rfl
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoCorputPhase -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def taoCorputPhase (x : Real) : Complex := Complex.exp ((2 * Real.pi * x : Real) * Complex.I)

theorem taoCorputPhase_norm (x : Real) : ‖taoCorputPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem taoCorputPhase_sub (x y : Real) : taoCorputPhase (x - y) = taoCorputPhase x * star (taoCorputPhase y) := by
  unfold taoCorputPhase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp <;> ring

def taoCorputPhaseSequence (f : Int → Real) (a : Int) (N : Nat) (n : Int) : Complex :=
  if n ∈ taoCorputInterval a N then taoCorputPhase (f n) else 0

theorem taoCorputPhaseSequence_on (f : Int → Real) (a : Int) (N : Nat) {n : Int} (hn : n ∈ taoCorputInterval a N) :
    taoCorputPhaseSequence f a N n = taoCorputPhase (f n) := by simp only [taoCorputPhaseSequence, if_pos hn]

theorem taoCorputPhaseSequence_off (f : Int → Real) (a : Int) (N : Nat) {n : Int} (hn : n ∉ taoCorputInterval a N) :
    taoCorputPhaseSequence f a N n = 0 := by simp only [taoCorputPhaseSequence, if_neg hn]

theorem taoCorputPhaseSequence_sum (f : Int → Real) (a : Int) (N : Nat) :
    taoCorputSum (taoCorputPhaseSequence f a N) a N = ∑ n ∈ taoCorputInterval a N, taoCorputPhase (f n) := by
  unfold taoCorputSum
  apply Finset.sum_congr rfl
  intro n hn
  exact taoCorputPhaseSequence_on f a N hn

def taoCorputOverlap (a : Int) (N h : Nat) : Finset Int :=
  (taoCorputInterval a N).filter (fun n => n + h ∈ taoCorputInterval a N)

theorem taoCorputOverlap_eq_interval (a : Int) (N h : Nat) (hh : h ≤ N) :
    taoCorputOverlap a N h = taoCorputInterval a (N - h) := by
  ext n
  simp only [taoCorputOverlap, taoCorputInterval, Finset.mem_filter, Finset.mem_Ico, Nat.cast_sub hh]
  omega

/-- Exact transport to the source I intersect (I-h) and phase difference. -/
theorem taoCorputPhaseSequence_correlation (f : Int → Real) (a : Int) (N h : Nat) :
    taoCorputCorrelation (taoCorputPhaseSequence f a N) a N h =
      ∑ n ∈ taoCorputOverlap a N h, taoCorputPhase (f (n + h) - f n) := by
  unfold taoCorputCorrelation taoCorputOverlap
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [taoCorputPhaseSequence_on f a N hn]
  by_cases hh : n + h ∈ taoCorputInterval a N
  · rw [taoCorputPhaseSequence_on f a N hh, if_pos hh]
    exact (taoCorputPhase_sub _ _).symm
  · rw [taoCorputPhaseSequence_off f a N hh, zero_mul, if_neg hh]

/-- The literal integer-interval exponential-sum instance of Tao's
Proposition 7, with both normalizations and all overlaps retained. -/
theorem taoCorput_exponential_sum_bound (f : Int → Real) (a : Int) (N H : Nat) (hH : 0 < H) (hHN : H ≤ N) :
    ‖∑ n ∈ taoCorputInterval a N, taoCorputPhase (f n)‖ / (N : Real) ≤
      2 * (1 / Real.sqrt (H : Real) + Real.sqrt ((1 / (H : Real)) *
        ∑ h ∈ Finset.Icc 1 H, ‖∑ n ∈ taoCorputOverlap a N h, taoCorputPhase (f (n + h) - f n)‖ / (N : Real))) := by
  have h := taoCorput_vdc_source_bound (taoCorputPhaseSequence f a N) a N H hH hHN
    (fun n hn => taoCorputPhaseSequence_off f a N hn) (by
      intro n hn
      rw [taoCorputPhaseSequence_on f a N hn, taoCorputPhase_norm])
  simpa only [taoCorputPhaseSequence_sum, taoCorputPhaseSequence_correlation] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPhaseChordBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoCorputPhase_add (x y : Real) : taoCorputPhase (x + y) = taoCorputPhase x * taoCorputPhase y := by
  unfold taoCorputPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem taoCorputPhase_sub_one_norm (u : Real) :
    ‖taoCorputPhase u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
  unfold taoCorputPhase
  rw [mul_comm ((2 * Real.pi * u : Real) : Complex) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * u) / 2 = Real.pi * u by ring, Real.norm_eq_abs, abs_mul]
  norm_num

/-- The source small-increment denominator bound, valid for both signs. -/
theorem taoCorputPhase_chord_lower {u : Real} (hu : |u| ≤ 1 / 2) :
    4 * |u| ≤ ‖taoCorputPhase u - 1‖ := by
  have harg : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have h := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  have he : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  rw [he] at h
  rw [taoCorputPhase_sub_one_norm]
  linarith

theorem taoCorputPhase_denominator_bound {δ u : Real} (hδ : 0 < δ) (hlow : δ ≤ |u|) (hhigh : |u| ≤ 1 / 2) :
    δ ≤ ‖taoCorputPhase u - 1‖ := by
  have h := taoCorputPhase_chord_lower hhigh
  linarith

theorem taoCorputPhase_denominator_ne_zero {δ u : Real} (hδ : 0 < δ) (hlow : δ ≤ |u|) (hhigh : |u| ≤ 1 / 2) :
    taoCorputPhase u - 1 ≠ 0 := by
  exact norm_pos_iff.mp (hδ.trans_le (taoCorputPhase_denominator_bound hδ hlow hhigh))

def taoCorputInversePhase (u : Real) : Complex := (taoCorputPhase u - 1)⁻¹

theorem taoCorputInversePhase_norm_bound {δ u : Real} (hδ : 0 < δ) (hlow : δ ≤ |u|) (hhigh : |u| ≤ 1 / 2) :
    ‖taoCorputInversePhase u‖ ≤ 1 / δ := by
  unfold taoCorputInversePhase
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le hδ (taoCorputPhase_denominator_bound hδ hlow hhigh)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoInversePhaseDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoCorputPhaseDerivative (u : Real) : Complex :=
  taoCorputPhase u * (((2 * Real.pi : Real) : Complex) * Complex.I)

theorem taoCorputPhase_hasDerivAt (u : Real) : HasDerivAt taoCorputPhase (taoCorputPhaseDerivative u) u := by
  have h := ((((hasDerivAt_id u).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  apply h.congr_deriv
  simp only [taoCorputPhaseDerivative, taoCorputPhase, mul_one, id_eq]

theorem taoCorputPhaseDerivative_norm (u : Real) : ‖taoCorputPhaseDerivative u‖ = 2 * Real.pi := by
  unfold taoCorputPhaseDerivative
  rw [Complex.norm_mul, taoCorputPhase_norm, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < 2 * Real.pi by positivity), Complex.norm_I]
  ring

def taoCorputInversePhaseDerivative (u : Real) : Complex :=
  -taoCorputPhaseDerivative u / (taoCorputPhase u - 1) ^ 2

theorem taoCorputInversePhase_hasDerivAt {u : Real} (hu : taoCorputPhase u - 1 ≠ 0) :
    HasDerivAt taoCorputInversePhase (taoCorputInversePhaseDerivative u) u := by
  have h := (hasDerivAt_inv (𝕜 := Complex) hu).comp u ((taoCorputPhase_hasDerivAt u).sub_const 1)
  apply h.congr_deriv
  unfold taoCorputInversePhaseDerivative
  ring

theorem taoCorputInversePhaseDerivative_norm (u : Real) :
    ‖taoCorputInversePhaseDerivative u‖ = (2 * Real.pi) / ‖taoCorputPhase u - 1‖ ^ 2 := by
  unfold taoCorputInversePhaseDerivative
  rw [Complex.norm_div, norm_neg, Complex.norm_pow, taoCorputPhaseDerivative_norm]

theorem taoCorputInversePhaseDerivative_bound {δ u : Real} (hδ : 0 < δ) (hlow : δ ≤ |u|) (hhigh : |u| ≤ 1 / 2) :
    ‖taoCorputInversePhaseDerivative u‖ ≤ (2 * Real.pi) / δ ^ 2 := by
  rw [taoCorputInversePhaseDerivative_norm]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ)
    (pow_le_pow_left₀ hδ.le (taoCorputPhase_denominator_bound hδ hlow hhigh) 2)

theorem taoCorputInversePhase_comp_hasDerivAt {g : Real → Real} {d x : Real}
    (hg : HasDerivAt g d x) (hne : taoCorputPhase (g x) - 1 ≠ 0) :
    HasDerivAt (fun t : Real => taoCorputInversePhase (g t)) (d • taoCorputInversePhaseDerivative (g x)) x :=
  (taoCorputInversePhase_hasDerivAt hne).scomp x hg

theorem taoCorputInversePhase_comp_derivative_bound {δ u d D : Real}
    (hδ : 0 < δ) (hlow : δ ≤ |u|) (hhigh : |u| ≤ 1 / 2) (hD : 0 ≤ D) (hd : |d| ≤ D) :
    ‖d • taoCorputInversePhaseDerivative u‖ ≤ D * ((2 * Real.pi) / δ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hd (taoCorputInversePhaseDerivative_bound hδ hlow hhigh) (norm_nonneg _) hD

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPhaseIncrementCalculus -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoPhaseIncrement (f : Real → Real) (x : Real) : Real := f (x + 1) - f x

def taoPhaseIncrementDerivative (f' : Real → Real) (x : Real) : Real := f' (x + 1) - f' x

theorem taoPhaseIncrement_subinterval {L U x : Real} (hx : x ∈ Set.Icc L (U - 1)) :
    Set.Icc x (x + 1) ⊆ Set.Icc L U := by
  intro t ht
  exact ⟨hx.1.trans ht.1, by linarith [hx.2, ht.2]⟩

/-- The mean-value point is inside the literal unit interval, so both
the upper and lower absolute derivative bounds apply without a sign choice. -/
theorem taoPhaseIncrement_derivative_value (f f' : Real → Real) {L U x : Real}
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t) (hx : x ∈ Set.Icc L (U - 1)) :
    ∃ c ∈ Set.Icc L U, f' c = taoPhaseIncrement f x := by
  have hsub := taoPhaseIncrement_subinterval hx
  have hc : ContinuousOn f (Set.Icc x (x + 1)) :=
    fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hcI, hcEq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hc
    (fun t ht => hf t (hsub ⟨ht.1.le, ht.2.le⟩))
  refine ⟨c, hsub ⟨hcI.1.le, hcI.2.le⟩, ?_⟩
  simpa only [show x + 1 - x = 1 by ring, div_one, taoPhaseIncrement] using hcEq

theorem taoPhaseIncrement_bounds (f f' : Real → Real) {L U x δ : Real}
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |f' t| ≤ 1 / 2) (hx : x ∈ Set.Icc L (U - 1)) :
    δ ≤ |taoPhaseIncrement f x| ∧ |taoPhaseIncrement f x| ≤ 1 / 2 := by
  obtain ⟨c, hc, hEq⟩ := taoPhaseIncrement_derivative_value f f' hf hx
  rw [← hEq]
  exact ⟨hlow c hc, hhigh c hc⟩

theorem taoPhaseIncrement_hasDerivAt (f f' : Real → Real) {L U x : Real}
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t) (hx : x ∈ Set.Icc L (U - 1)) :
    HasDerivAt (taoPhaseIncrement f) (taoPhaseIncrementDerivative f' x) x := by
  have hsub := taoPhaseIncrement_subinterval hx
  have hx0 := hsub (show x ∈ Set.Icc x (x + 1) by constructor <;> linarith)
  have hx1 := hsub (show x + 1 ∈ Set.Icc x (x + 1) by constructor <;> linarith)
  have h := ((hf (x + 1) hx1).comp x ((hasDerivAt_id x).add_const 1)).sub (hf x hx0)
  simpa only [taoPhaseIncrement, taoPhaseIncrementDerivative, Function.comp_apply, mul_one] using! h

theorem taoPhaseIncrement_derivative_bound (f' f'' : Real → Real) {L U x D : Real}
    (hf' : ∀ t ∈ Set.Icc L U, HasDerivAt f' (f'' t) t)
    (hD : ∀ t ∈ Set.Icc L U, |f'' t| ≤ D) (hx : x ∈ Set.Icc L (U - 1)) :
    |taoPhaseIncrementDerivative f' x| ≤ D := by
  have hsub := taoPhaseIncrement_subinterval hx
  have hx0 := hsub (show x ∈ Set.Icc x (x + 1) by constructor <;> linarith)
  have hx1 := hsub (show x + 1 ∈ Set.Icc x (x + 1) by constructor <;> linarith)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf' t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hD t ht)
    (convex_Icc L U) hx0 hx1
  simpa only [Real.norm_eq_abs, show x + 1 - x = 1 by ring, abs_one, mul_one, taoPhaseIncrementDerivative] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoShiftDifferenceCalculus -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory


def taoShiftDifference (f : Real → Real) (h x : Real) : Real := f (x + h) - f x

theorem taoShiftDifference_subinterval {L U h x : Real} (hh : 0 ≤ h)
    (hx : x ∈ Set.Icc L (U - h)) : Set.Icc x (x + h) ⊆ Set.Icc L U := by
  intro t ht
  exact ⟨hx.1.trans ht.1, by linarith [hx.2, ht.2]⟩

theorem taoShiftDifference_hasDerivAt (f f' : Real → Real) {L U h x : Real} (hh : 0 ≤ h)
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t) (hx : x ∈ Set.Icc L (U - h)) :
    HasDerivAt (taoShiftDifference f h) (taoShiftDifference f' h x) x := by
  have hsub := taoShiftDifference_subinterval hh hx
  have hx0 := hsub (show x ∈ Set.Icc x (x + h) by constructor <;> linarith)
  have hx1 := hsub (show x + h ∈ Set.Icc x (x + h) by constructor <;> linarith)
  have hder := ((hf (x + h) hx1).comp x ((hasDerivAt_id x).add_const h)).sub (hf x hx0)
  simpa only [taoShiftDifference, Function.comp_apply, mul_one] using! hder

/-- The literal fundamental-theorem identity used by Tao's differencing
step, on a subinterval of the original derivative domain. -/
theorem taoShiftDifference_eq_integral (f f' : Real → Real) {L U h x : Real} (hh : 0 ≤ h)
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc L U)) (hx : x ∈ Set.Icc L (U - h)) :
    taoShiftDifference f h x = ∫ t in x..x + h, f' t := by
  have hsub := taoShiftDifference_subinterval hh hx
  have hle : x ≤ x + h := by linarith
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hf t (hsub ⟨ht.1.le, ht.2.le⟩))
    ((hc.mono hsub).intervalIntegrable_of_Icc hle)

/-- A continuous real derivative bounded away from zero cannot switch
sign inside the original connected interval. No sign is assumed. -/
theorem taoShiftDifference_derivative_sign (g : Real → Real) {L U δ : Real}
    (hδ : 0 < δ) (hc : ContinuousOn g (Set.Icc L U))
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |g t|) :
    (∀ t ∈ Set.Icc L U, δ ≤ g t) ∨ (∀ t ∈ Set.Icc L U, g t ≤ -δ) := by
  by_cases hp : ∀ t ∈ Set.Icc L U, 0 ≤ g t
  · left
    intro t ht
    simpa only [abs_of_nonneg (hp t ht)] using hlow t ht
  · push_neg at hp
    obtain ⟨y, hy, hyneg⟩ := hp
    right
    intro t ht
    have htneg : g t ≤ 0 := by
      by_contra htpos
      have htpos' : 0 < g t := lt_of_not_ge htpos
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value hy ht hc ⟨hyneg.le, htpos'.le⟩
      have hzlow := hlow z hz
      rw [hz0, abs_zero] at hzlow
      linarith
    have h := hlow t ht
    rw [abs_of_nonpos htneg] at h
    linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoShiftDifferenceBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory


theorem taoShiftDifference_integral_bounds (g : Real → Real) {L U h x δ D : Real}
    (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ContinuousOn g (Set.Icc L U))
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |g t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |g t| ≤ D) (hx : x ∈ Set.Icc L (U - h)) :
    h * δ ≤ |∫ t in x..x + h, g t| ∧ |∫ t in x..x + h, g t| ≤ h * D := by
  have hsub := taoShiftDifference_subinterval hh hx
  have hle : x ≤ x + h := by linarith
  have hc' := hc.mono hsub
  have hint : IntervalIntegrable g volume x (x + h) := hc'.intervalIntegrable_of_Icc hle
  have habsint : IntervalIntegrable (fun t => |g t|) volume x (x + h) :=
    hc'.abs.intervalIntegrable_of_Icc hle
  have hconst (c : Real) : (∫ _t in x..x + h, c) = h * c := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, show x + h - x = h by ring]
  constructor
  · rcases taoShiftDifference_derivative_sign g hδ hc hlow with hp | hn
    · have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const) hint
        (fun t ht => hp t (hsub ht))
      rw [hconst δ] at hmono
      exact hmono.trans (le_abs_self _)
    · have hmono := intervalIntegral.integral_mono_on hle hint (intervalIntegrable_const)
        (fun t ht => hn t (hsub ht))
      rw [hconst (-δ)] at hmono
      have habs := neg_le_abs (∫ t in x..x + h, g t)
      nlinarith
  · have hmono := intervalIntegral.integral_mono_on hle habsint (intervalIntegrable_const)
      (fun t ht => hhigh t (hsub ht))
    rw [hconst D] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hle).trans hmono

/-- The original FTC transport preserves both derivative bounds and the
factor h, including h=0, with no extension beyond the overlap interval. -/
theorem taoShiftDifference_bounds (f f' : Real → Real) {L U h x δ D : Real}
    (hδ : 0 < δ) (hh : 0 ≤ h)
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc L U))
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |f' t| ≤ D) (hx : x ∈ Set.Icc L (U - h)) :
    h * δ ≤ |taoShiftDifference f h x| ∧ |taoShiftDifference f h x| ≤ h * D := by
  rw [taoShiftDifference_eq_integral f f' hh hf hc hx]
  exact taoShiftDifference_integral_bounds f' hδ hh hc hlow hhigh hx

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoShiftDifferenceScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- At every derivative order, the source parameter changes from T to
h*T/N while the original ambient scale N and the factor A are retained. -/
theorem taoShiftDifference_scaled_bounds (g g' : Real → Real) (j : Nat) {L U h x A N T : Real}
    (hA : 0 < A) (hN : 0 < N) (hT : 0 < T) (hh : 0 ≤ h)
    (hg : ∀ t ∈ Set.Icc L U, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Set.Icc L U))
    (hlow : ∀ t ∈ Set.Icc L U, T / (A * N ^ (j + 1)) ≤ |g' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |g' t| ≤ A * T / N ^ (j + 1))
    (hx : x ∈ Set.Icc L (U - h)) :
    (h * T / N) / (A * N ^ j) ≤ |taoShiftDifference g h x| ∧
      |taoShiftDifference g h x| ≤ A * (h * T / N) / N ^ j := by
  have hδ : 0 < T / (A * N ^ (j + 1)) := by positivity
  have hb := taoShiftDifference_bounds g g' hδ hh hg hc hlow hhigh hx
  have hlo : h * (T / (A * N ^ (j + 1))) = (h * T / N) / (A * N ^ j) := by
    rw [pow_succ]
    field_simp
    <;> ring
  have hhi : h * (A * T / N ^ (j + 1)) = A * (h * T / N) / N ^ j := by
    rw [pow_succ]
    field_simp
    <;> ring
  simpa only [hlo, hhi] using hb

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoDerivativeFamily -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The source derivative list: F 0 is the phase, each F (j+1) is
proved to differentiate F j on the original closed interval. No
exponential-sum estimate is part of these hypotheses. -/
def taoDerivativeHypotheses (F : Nat → Real → Real) (k : Nat) (L U A N T : Real) : Prop :=
  (∀ j ≤ k, ∀ x ∈ Set.Icc L U, HasDerivAt (F j) (F (j + 1) x) x) ∧
  ContinuousOn (F (k + 1)) (Set.Icc L U) ∧
  ∀ j ∈ Finset.Icc 1 (k + 1), ∀ x ∈ Set.Icc L U,
    T / (A * N ^ j) ≤ |F j x| ∧ |F j x| ≤ A * T / N ^ j

theorem taoDerivativeHypotheses_continuous {F : Nat → Real → Real} {k j : Nat} {L U A N T : Real}
    (hF : taoDerivativeHypotheses F k L U A N T) (hj : j ≤ k + 1) :
    ContinuousOn (F j) (Set.Icc L U) := by
  by_cases htop : j = k + 1
  · simpa only [htop] using hF.2.1
  · exact fun x hx => (hF.1 j (by omega) x hx).continuousAt.continuousWithinAt

theorem taoDerivativeHypotheses_restrict {F : Nat → Real → Real} {k : Nat} {L U L' U' A N T : Real}
    (hF : taoDerivativeHypotheses F k L U A N T) (hsub : Set.Icc L' U' ⊆ Set.Icc L U) :
    taoDerivativeHypotheses F k L' U' A N T := by
  exact ⟨fun j hj x hx => hF.1 j hj x (hsub hx), hF.2.1.mono hsub,
    fun j hj x hx => hF.2.2 j hj x (hsub hx)⟩

/-- Every derivative in the shifted list is the literal difference of
the original derivative. The parameter changes to h*T/N by the proved
FTC transport, and the domain becomes exactly [L,U-h]. -/
theorem taoDerivativeHypotheses_difference {F : Nat → Real → Real} {k : Nat} {L U h A N T : Real}
    (hF : taoDerivativeHypotheses F (k + 1) L U A N T)
    (hA : 0 < A) (hN : 0 < N) (hT : 0 < T) (hh : 0 ≤ h) :
    taoDerivativeHypotheses (fun j => taoShiftDifference (F j) h) k L (U - h) A N (h * T / N) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj x hx
    exact taoShiftDifference_hasDerivAt (F j) (F (j + 1)) hh
      (hF.1 j (by omega)) hx
  · intro x hx
    exact (taoShiftDifference_hasDerivAt (F (k + 1)) (F ((k + 1) + 1)) hh
      (hF.1 (k + 1) le_rfl) hx).continuousAt.continuousWithinAt
  · intro j hj x hx
    have hj' := Finset.mem_Icc.mp hj
    have hjnext : j + 1 ∈ Finset.Icc 1 ((k + 1) + 1) := Finset.mem_Icc.mpr (by omega)
    exact taoShiftDifference_scaled_bounds (F j) (F (j + 1)) j hA hN hT hh
      (hF.1 j hj'.2) (taoDerivativeHypotheses_continuous hF (by omega))
      (fun t ht => (hF.2.2 (j + 1) hjnext t ht).1)
      (fun t ht => (hF.2.2 (j + 1) hjnext t ht).2) hx

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcExponents -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVdcAlpha (k : Nat) : Real := 1 / (2 : Real) ^ (k - 2)
def taoVdcBeta (k : Nat) : Real := 1 / ((2 : Real) ^ k - 2)

theorem taoVdcAlpha_pos (k : Nat) : 0 < taoVdcAlpha k := by unfold taoVdcAlpha; positivity

theorem taoVdcAlpha_le_one (k : Nat) : taoVdcAlpha k ≤ 1 := by
  unfold taoVdcAlpha
  apply (div_le_iff₀ (by positivity : (0 : Real) < 2 ^ (k - 2))).2
  simpa using (one_le_pow₀ (by norm_num : (1 : Real) ≤ 2) : (1 : Real) ≤ 2 ^ (k - 2))

theorem taoVdcBeta_pos {k : Nat} (hk : 2 ≤ k) : 0 < taoVdcBeta k := by
  have hpow : (2 : Real) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  unfold taoVdcBeta
  norm_num at hpow
  have hden : 0 < (2 : Real) ^ k - 2 := by linarith
  positivity

theorem taoVdcBeta_le_half {k : Nat} (hk : 2 ≤ k) : taoVdcBeta k ≤ 1 / 2 := by
  have hpow : (2 : Real) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  norm_num at hpow
  unfold taoVdcBeta
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem taoVdcAlpha_two : taoVdcAlpha 2 = 1 := by norm_num [taoVdcAlpha]
theorem taoVdcBeta_two : taoVdcBeta 2 = 1 / 2 := by norm_num [taoVdcBeta]

theorem taoVdcAlpha_succ {k : Nat} (hk : 2 ≤ k) :
    taoVdcAlpha (k + 1) = taoVdcAlpha k / 2 := by
  have hindex : k + 1 - 2 = (k - 2) + 1 := by omega
  unfold taoVdcAlpha
  rw [hindex, pow_succ]
  ring

theorem taoVdcBeta_succ {k : Nat} (hk : 2 ≤ k) :
    taoVdcBeta (k + 1) = taoVdcBeta k / (2 * (1 + taoVdcBeta k)) := by
  have hpow : (2 : Real) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  norm_num at hpow
  have hden : (2 : Real) ^ k - 2 ≠ 0 := by linarith
  unfold taoVdcBeta
  rw [pow_succ]
  field_simp [hden]
  <;> ring

/-- For k>=3 this is the exact source A-exponent 1/2^(k-3).
Using twice alpha also retains the source value 2 at k=2. -/
theorem taoVdc_source_amplitude_exponent {k : Nat} (hk : 3 ≤ k) :
    2 * taoVdcAlpha k = 1 / (2 : Real) ^ (k - 3) := by
  have hindex : k - 2 = (k - 3) + 1 := by omega
  unfold taoVdcAlpha
  rw [hindex, pow_succ]
  field_simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeShift -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoSecondDerivativeShift (A T : Real) (N : Nat) : Nat :=
  ⌊(N : Real) ^ 2 / (2 * A * T)⌋₊

theorem taoSecondDerivative_shift_scale_bounds {A T : Real} {N : Nat}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T)
    (hlo : (N : Real) / (2 * A) ≤ T) (hhi : T ≤ (N : Real) ^ 2 / (2 * A)) :
    1 ≤ (N : Real) ^ 2 / (2 * A * T) ∧ (N : Real) ^ 2 / (2 * A * T) ≤ N := by
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have h2A : 0 < 2 * A := by positivity
  have hden : 0 < 2 * A * T := by positivity
  have hlow := (div_le_iff₀ h2A).mp hlo
  have hhigh := (le_div_iff₀ h2A).mp hhi
  constructor
  · apply (le_div_iff₀ hden).2
    nlinarith
  · apply (div_le_iff₀ hden).2
    nlinarith [mul_le_mul_of_nonneg_left hlow hNp.le]

theorem taoSecondDerivative_floor_half {X : Real} (hX : 1 ≤ X) :
    X / 2 ≤ (⌊X⌋₊ : Real) ∧ (⌊X⌋₊ : Real) ≤ X := by
  have hfloor : 1 ≤ ⌊X⌋₊ := (Nat.one_le_floor_iff X).2 hX
  have hfloorR : 1 ≤ (⌊X⌋₊ : Real) := by exact_mod_cast hfloor
  exact ⟨by linarith [Nat.lt_floor_add_one X], Nat.floor_le (by linarith)⟩

/-- Rounding the source H=N^2/(2*A*T) down loses at most a factor two.
The three admissibility facts are proved, not supplied as extra inputs. -/
theorem taoSecondDerivative_shift_admissible {A T : Real} {N : Nat}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T)
    (hlo : (N : Real) / (2 * A) ≤ T) (hhi : T ≤ (N : Real) ^ 2 / (2 * A)) :
    0 < taoSecondDerivativeShift A T N ∧ taoSecondDerivativeShift A T N ≤ N ∧
      (taoSecondDerivativeShift A T N : Real) * T / N ≤ (N : Real) / (2 * A) := by
  obtain ⟨hXlo, hXhi⟩ := taoSecondDerivative_shift_scale_bounds hA hN hT hlo hhi
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hfloor := (taoSecondDerivative_floor_half hXlo).2
  refine ⟨Nat.floor_pos.mpr hXlo, Nat.floor_le_of_le hXhi, ?_⟩
  calc
    _ ≤ ((N : Real) ^ 2 / (2 * A * T)) * T / N :=
      (div_le_div_iff_of_pos_right hNp).2 (mul_le_mul_of_nonneg_right hfloor hT.le)
    _ = (N : Real) / (2 * A) := by field_simp
      <;> ring

theorem taoSecondDerivative_shift_inverse_bound {A T : Real} {N : Nat}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T)
    (hlo : (N : Real) / (2 * A) ≤ T) (hhi : T ≤ (N : Real) ^ 2 / (2 * A)) :
    1 / (taoSecondDerivativeShift A T N : Real) ≤ 4 * A * T / (N : Real) ^ 2 := by
  have hX := (taoSecondDerivative_shift_scale_bounds hA hN hT hlo hhi).1
  have hAp : 0 < A := by linarith
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hhalf := (taoSecondDerivative_floor_half hX).1
  calc
    _ ≤ 1 / (((N : Real) ^ 2 / (2 * A * T)) / 2) :=
      one_div_le_one_div_of_le (by positivity) hhalf
    _ = 4 * A * T / (N : Real) ^ 2 := by field_simp
      <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoSecondDerivativeRate (N T : Real) : Real :=
  Real.log (2 + T) / Real.sqrt T + Real.sqrt T / N

theorem taoSecondDerivative_log_lower {T : Real} (hT : 0 ≤ T) : 1 / 2 ≤ Real.log (2 + T) := by
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : Real) < 2)
  norm_num at htwo
  exact htwo.trans (Real.log_le_log (by norm_num) (by linarith))

theorem taoSecondDerivative_rate_nonneg {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    0 ≤ taoSecondDerivativeRate N T := by
  have hL : 0 ≤ Real.log (2 + T) := by linarith [taoSecondDerivative_log_lower hT.le]
  unfold taoSecondDerivativeRate
  positivity

theorem taoSecondDerivative_inverse_sqrt_le_rate {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    1 / Real.sqrt T ≤ 2 * taoSecondDerivativeRate N T := by
  have hq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hL : 1 ≤ 2 * Real.log (2 + T) := by linarith [taoSecondDerivative_log_lower hT.le]
  have hdiv := (div_le_div_iff_of_pos_right hq).2 hL
  have hterm : 0 ≤ Real.sqrt T / N := by positivity
  unfold taoSecondDerivativeRate
  calc
    _ ≤ 2 * Real.log (2 + T) / Real.sqrt T := hdiv
    _ ≤ 2 * Real.log (2 + T) / Real.sqrt T + 2 * (Real.sqrt T / N) := by linarith
    _ = _ := by ring

theorem taoSecondDerivative_trivial_large_A {A N T : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hbig : Real.sqrt T ≤ A ^ 2) :
    1 ≤ 2 * A ^ 2 * taoSecondDerivativeRate N T := by
  have hq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hratio : 1 ≤ A ^ 2 / Real.sqrt T := (le_div_iff₀ hq).2 (by simpa using hbig)
  have hr := mul_le_mul_of_nonneg_left (taoSecondDerivative_inverse_sqrt_le_rate hN hT) (sq_nonneg A)
  apply hratio.trans
  calc
    _ = A ^ 2 * (1 / Real.sqrt T) := by ring
    _ ≤ A ^ 2 * (2 * taoSecondDerivativeRate N T) := hr
    _ = _ := by ring

theorem taoSecondDerivative_small_T_comparison {A N T : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hsmallA : A ^ 2 ≤ Real.sqrt T) :
    A ^ 3 / T ≤ 2 * A ^ 2 * taoSecondDerivativeRate N T := by
  have hAp : 0 < A := by linarith
  have hq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hAq : A ≤ Real.sqrt T := by nlinarith
  have hsq := Real.sq_sqrt hT.le
  have hcompare : A ^ 3 / T ≤ A ^ 2 / Real.sqrt T := by
    apply (div_le_div_iff₀ hT hq).2
    have hmul := mul_le_mul_of_nonneg_left hAq (show 0 ≤ A ^ 2 * Real.sqrt T by positivity)
    have he : A ^ 2 * Real.sqrt T * Real.sqrt T = A ^ 2 * T := by
      rw [mul_assoc, ← sq, hsq]
    nlinarith
  have hr := mul_le_mul_of_nonneg_left (taoSecondDerivative_inverse_sqrt_le_rate hN hT) (sq_nonneg A)
  apply hcompare.trans
  calc
    _ = A ^ 2 * (1 / Real.sqrt T) := by ring
    _ ≤ A ^ 2 * (2 * taoSecondDerivativeRate N T) := hr
    _ = _ := by ring

theorem taoSecondDerivative_trivial_large_T {A N T : Real}
    (hA : 1 ≤ A) (hN : 0 < N) (hT : 0 < T) (hlarge : N ^ 2 / (2 * A) ≤ T) :
    1 ≤ 2 * A ^ 2 * taoSecondDerivativeRate N T := by
  have hAp : 0 < A := by linarith
  have hq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hA4 : A ≤ A ^ 4 := by nlinarith [sq_nonneg (A ^ 2 - 1)]
  have hlarge' := (div_le_iff₀ (show 0 < 2 * A by positivity)).mp hlarge
  have hsq := Real.sq_sqrt hT.le
  have hNbound : N ≤ 2 * A ^ 2 * Real.sqrt T := by
    have hmul := mul_le_mul_of_nonneg_right hA4 hT.le
    have hright : (2 * A ^ 2 * Real.sqrt T) ^ 2 = 4 * A ^ 4 * T := by
      calc
        _ = 4 * A ^ 4 * (Real.sqrt T) ^ 2 := by ring
        _ = _ := by rw [hsq]
    apply (sq_le_sq₀ hN.le (show 0 ≤ 2 * A ^ 2 * Real.sqrt T by positivity)).mp
    rw [hright]
    nlinarith [mul_pos hAp hT]
  have hratio : 1 ≤ 2 * A ^ 2 * Real.sqrt T / N := (le_div_iff₀ hN).2 (by simpa using hNbound)
  have hL : 0 ≤ Real.log (2 + T) / Real.sqrt T :=
    div_nonneg (by linarith [taoSecondDerivative_log_lower hT.le]) hq.le
  unfold taoSecondDerivativeRate
  calc
    _ ≤ 2 * A ^ 2 * Real.sqrt T / N := hratio
    _ = (2 * A ^ 2) * (Real.sqrt T / N) := by ring
    _ ≤ (2 * A ^ 2) * (Real.log (2 + T) / Real.sqrt T + Real.sqrt T / N) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL) (by positivity)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoVdcRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The two terms displayed in Proposition 10, with the literal k,N,T
parameters. Alpha is 1/2^(k-2), beta is 1/(2^k-2). -/
def taoVdcRate (k : Nat) (N T : Real) : Real :=
  (1 / N ^ (taoVdcAlpha k)) * (N ^ k / T) ^ (taoVdcBeta k) *
      (Real.log (2 + T)) ^ (taoVdcAlpha k) + (T / N ^ k) ^ (taoVdcBeta k)

theorem taoVdcRate_pos (k : Nat) {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    0 < taoVdcRate k N T := by
  have hL : 0 < Real.log (2 + T) := Real.log_pos (by linarith)
  unfold taoVdcRate
  positivity

theorem taoVdcRate_two {N T : Real} (hN : 0 < N) (hT : 0 < T) :
    taoVdcRate 2 N T = taoSecondDerivativeRate N T := by
  unfold taoVdcRate taoSecondDerivativeRate
  rw [taoVdcAlpha_two, taoVdcBeta_two]
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_div (sq_nonneg N), Real.sqrt_sq hN.le, Real.sqrt_div hT.le, Real.sqrt_sq hN.le]
  field_simp
  <;> ring

theorem taoVdc_amplitude_two (A : Real) : A ^ (2 * taoVdcAlpha 2) = A ^ 2 := by
  norm_num [taoVdcAlpha]

/-- Exact phase-scale change, before the sum in h. Only the source
monotonicity log(2+h*T/N)<=log(2+T) is used for the logarithmic term. -/
theorem taoVdcRate_difference_bound (k : Nat) {N T h : Real} (hN : 0 < N) (hT : 0 < T)
    (hh : 0 < h) (hhN : h ≤ N) :
    taoVdcRate k N (h * T / N) ≤
      ((1 / N ^ (taoVdcAlpha k)) * (N ^ (k + 1) / T) ^ (taoVdcBeta k) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k)) * h ^ (-taoVdcBeta k) +
      (T / N ^ (k + 1)) ^ (taoVdcBeta k) * h ^ (taoVdcBeta k) := by
  have hnew : 0 < h * T / N := by positivity
  have hsmall : h * T / N ≤ T := (div_le_iff₀ hN).2 (by nlinarith [mul_le_mul_of_nonneg_right hhN hT.le])
  have hlog : Real.log (2 + h * T / N) ≤ Real.log (2 + T) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogpow := Real.rpow_le_rpow (Real.log_nonneg (by linarith : 1 ≤ 2 + h * T / N)) hlog (taoVdcAlpha_pos k).le
  have hfirst : N ^ k / (h * T / N) = (N ^ (k + 1) / T) / h := by rw [pow_succ]; field_simp
    <;> ring
  have hsecond : (h * T / N) / N ^ k = (T / N ^ (k + 1)) * h := by rw [pow_succ]; field_simp
    <;> ring
  unfold taoVdcRate
  rw [hfirst, hsecond, Real.div_rpow (by positivity) hh.le, Real.mul_rpow (by positivity) hh.le,
    Real.rpow_neg hh.le]
  have hcoeff : 0 ≤ (1 / N ^ (taoVdcAlpha k)) * ((N ^ (k + 1) / T) ^ (taoVdcBeta k) / h ^ (taoVdcBeta k)) := by positivity
  calc
    _ ≤ (1 / N ^ (taoVdcAlpha k)) * ((N ^ (k + 1) / T) ^ (taoVdcBeta k) / h ^ (taoVdcBeta k)) *
        (Real.log (2 + T)) ^ (taoVdcAlpha k) + (T / N ^ (k + 1)) ^ (taoVdcBeta k) * h ^ (taoVdcBeta k) :=
      add_le_add (mul_le_mul_of_nonneg_left hlogpow hcoeff) le_rfl
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFirstDerivativeWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoFirstDerivativeWeight (f : Real → Real) (x : Real) : Complex :=
  taoCorputInversePhase (taoPhaseIncrement f x)

def taoFirstDerivativeWeightDerivative (f f' : Real → Real) (x : Real) : Complex :=
  taoPhaseIncrementDerivative f' x • taoCorputInversePhaseDerivative (taoPhaseIncrement f x)

theorem taoFirstDerivativeWeight_norm_bound (f f' : Real → Real) {L U x δ : Real}
    (hδ : 0 < δ) (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |f' t| ≤ 1 / 2) (hx : x ∈ Set.Icc L (U - 1)) :
    ‖taoFirstDerivativeWeight f x‖ ≤ 1 / δ := by
  obtain ⟨hlo, hhi⟩ := taoPhaseIncrement_bounds f f' hf hlow hhigh hx
  exact taoCorputInversePhase_norm_bound hδ hlo hhi

theorem taoFirstDerivativeWeight_hasDerivAt (f f' : Real → Real) {L U x δ : Real}
    (hδ : 0 < δ) (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |f' t| ≤ 1 / 2) (hx : x ∈ Set.Icc L (U - 1)) :
    HasDerivAt (taoFirstDerivativeWeight f) (taoFirstDerivativeWeightDerivative f f' x) x := by
  obtain ⟨hlo, hhi⟩ := taoPhaseIncrement_bounds f f' hf hlow hhigh hx
  exact taoCorputInversePhase_comp_hasDerivAt (taoPhaseIncrement_hasDerivAt f f' hf hx)
    (taoCorputPhase_denominator_ne_zero hδ hlo hhi)

theorem taoFirstDerivativeWeight_derivative_bound (f f' f'' : Real → Real) {L U x δ D : Real}
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc L U, HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |f' t| ≤ 1 / 2)
    (hsecond : ∀ t ∈ Set.Icc L U, |f'' t| ≤ D) (hx : x ∈ Set.Icc L (U - 1)) :
    ‖taoFirstDerivativeWeightDerivative f f' x‖ ≤ D * ((2 * Real.pi) / δ ^ 2) := by
  obtain ⟨hlo, hhi⟩ := taoPhaseIncrement_bounds f f' hf hlow hhigh hx
  exact taoCorputInversePhase_comp_derivative_bound hδ hlo hhi hD
    (taoPhaseIncrement_derivative_bound f' f'' hf' hsecond hx)

/-- The original inverse denominator varies by at most the integral of its
derivative bound on the literal common increment domain. -/
theorem taoFirstDerivativeWeight_variation (f f' f'' : Real → Real) {L U x y δ D : Real}
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Set.Icc L U, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc L U, HasDerivAt f' (f'' t) t)
    (hlow : ∀ t ∈ Set.Icc L U, δ ≤ |f' t|)
    (hhigh : ∀ t ∈ Set.Icc L U, |f' t| ≤ 1 / 2)
    (hsecond : ∀ t ∈ Set.Icc L U, |f'' t| ≤ D)
    (hx : x ∈ Set.Icc L (U - 1)) (hy : y ∈ Set.Icc L (U - 1)) :
    ‖taoFirstDerivativeWeight f y - taoFirstDerivativeWeight f x‖ ≤
      (D * ((2 * Real.pi) / δ ^ 2)) * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (taoFirstDerivativeWeight_hasDerivAt f f' hδ hf hlow hhigh ht).hasDerivWithinAt)
    (fun t ht => taoFirstDerivativeWeight_derivative_bound f f' f'' hδ hD hf hf' hlow hhigh hsecond ht)
    (convex_Icc L (U - 1)) hx hy
  simpa only [Real.norm_eq_abs] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFirstDerivativeAbel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The source finite summation-by-parts identity, with both endpoint
coefficients and every interior difference retained. -/
theorem taoFirstDerivative_abel_identity (z w : Nat → Complex) (m : Nat) :
    (∑ n ∈ Finset.range (m + 1), (z (n + 1) - z n) * w n) =
      z (m + 1) * w m - z 0 * w 0 +
      ∑ n ∈ Finset.range m, z (n + 1) * (w n - w (n + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

theorem taoFirstDerivative_abel_norm_bound (z w : Nat → Complex) (m : Nat) {W V : Real}
    (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hz : ∀ n ≤ m + 1, ‖z n‖ ≤ 1)
    (hw : ∀ n ≤ m, ‖w n‖ ≤ W)
    (hvar : ∀ n < m, ‖w (n + 1) - w n‖ ≤ V) :
    ‖∑ n ∈ Finset.range (m + 1), (z (n + 1) - z n) * w n‖ ≤ 2 * W + (m : Real) * V := by
  have hleft : ‖z (m + 1) * w m‖ ≤ W := by
    rw [Complex.norm_mul]
    exact (mul_le_mul (hz (m + 1) le_rfl) (hw m le_rfl) (norm_nonneg _) (by norm_num)).trans_eq (one_mul W)
  have hright : ‖z 0 * w 0‖ ≤ W := by
    rw [Complex.norm_mul]
    exact (mul_le_mul (hz 0 (by omega)) (hw 0 (by omega)) (norm_nonneg _) (by norm_num)).trans_eq (one_mul W)
  have hmiddle : ‖∑ n ∈ Finset.range m, z (n + 1) * (w n - w (n + 1))‖ ≤ (m : Real) * V := by
    calc
      _ ≤ ∑ n ∈ Finset.range m, ‖z (n + 1) * (w n - w (n + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range m, V := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_range.mp hn
        rw [Complex.norm_mul, norm_sub_rev]
        exact (mul_le_mul (hz (n + 1) (by omega)) (hvar n hn') (norm_nonneg _) (by norm_num)).trans_eq (one_mul V)
      _ = _ := by simp [nsmul_eq_mul]
  rw [taoFirstDerivative_abel_identity]
  have h := (norm_add_le (z (m + 1) * w m - z 0 * w 0)
    (∑ n ∈ Finset.range m, z (n + 1) * (w n - w (n + 1))))
  have hsub := norm_sub_le (z (m + 1) * w m) (z 0 * w 0)
  linarith

theorem taoFirstDerivative_phase_identity (u v : Real) (hne : taoCorputPhase (v - u) - 1 ≠ 0) :
    taoCorputPhase u = (taoCorputPhase v - taoCorputPhase u) * taoCorputInversePhase (v - u) := by
  have hphase : taoCorputPhase v = taoCorputPhase u * taoCorputPhase (v - u) := by
    rw [← taoCorputPhase_add, show u + (v - u) = v by ring]
  rw [hphase]
  unfold taoCorputInversePhase
  have hmul := mul_inv_cancel₀ hne
  calc
    _ = taoCorputPhase u * 1 := by ring
    _ = taoCorputPhase u * ((taoCorputPhase (v - u) - 1) * (taoCorputPhase (v - u) - 1)⁻¹) := by rw [hmul]
    _ = _ := by ring

end

end Erdos1212Kernel
end
