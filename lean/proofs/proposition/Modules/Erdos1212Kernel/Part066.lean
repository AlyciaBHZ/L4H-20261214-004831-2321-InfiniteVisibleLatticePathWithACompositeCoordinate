import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part001
import Erdos1212Kernel.Part004
import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part010
import Erdos1212Kernel.Part019
import Erdos1212Kernel.Part020
import Erdos1212Kernel.Part065
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/- Erdos1212Kernel.VaughanPolynomialPrimeStateGap -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def vaughanEffectiveRank (A Y : Real) (Q : Finset Nat) : Nat :=
  max (vaughanRankThreshold A) (max Q.card (Nat.ceil (2 * Y)))

theorem vaughanEffectiveRank_threshold (A Y : Real) (Q : Finset Nat) :
    vaughanRankThreshold A ≤ vaughanEffectiveRank A Y Q :=
  le_max_left _ _

theorem vaughanEffectiveRank_card (A Y : Real) (Q : Finset Nat) :
    Q.card ≤ vaughanEffectiveRank A Y Q :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem vaughanEffectiveRank_level_large {A Y : Real} (hA : 192 ≤ A) (hY : 0 ≤ Y)
    (Q : Finset Nat) :
    Y ≤ (vaughanIntervalLength A (vaughanEffectiveRank A Y Q) : Real) := by
  let rank := vaughanEffectiveRank A Y Q
  obtain ⟨hr0, hu2, _hlogr, hscale⟩ :=
    vaughanRankThreshold_data hA (vaughanEffectiveRank_threshold A Y Q)
  have hceil : ((Nat.ceil (2 * Y) : Nat) : Real) ≤ (rank : Real) := by
    exact_mod_cast (show Nat.ceil (2 * Y) ≤ rank from
      (le_max_right Q.card (Nat.ceil (2 * Y))).trans (le_max_right _ _))
  have hYrank : 2 * Y ≤ (rank : Real) := (Nat.le_ceil (2 * Y)).trans hceil
  have hrOne : (1 : Real) ≤ rank := by exact_mod_cast (show 1 ≤ rank by omega)
  have hrSq : (rank : Real) ≤ (rank : Real) ^ 2 := by nlinarith only [hrOne]
  have he : (2 : Real) ≤ Real.exp (2 * A) := by
    have hh := Real.add_one_le_exp (2 * A)
    linarith only [hA, hh]
  have huPow : (1 : Real) ≤ Real.log (2 * (rank : Real)) ^ 4 :=
    one_le_pow₀ (by linarith only [hu2])
  have hH : 2 * (rank : Real) ^ 2 ≤ vaughanIntervalScale A rank := by
    unfold vaughanIntervalScale
    have hh : Real.exp (2 * A) * (rank : Real) ^ 2 ≤
        Real.exp (2 * A) * (rank : Real) ^ 2 * Real.log (2 * (rank : Real)) ^ 4 :=
      by
        have hmul := mul_le_mul_of_nonneg_left huPow
          (mul_nonneg (Real.exp_pos (2 * A)).le (sq_nonneg (rank : Real)))
        simpa only [mul_one] using hmul
    have heScaled := mul_le_mul_of_nonneg_right he (sq_nonneg (rank : Real))
    calc
      _ ≤ Real.exp (2 * A) * (rank : Real) ^ 2 := by simpa only [mul_comm] using heScaled
      _ ≤ _ := by simpa only [mul_assoc, mul_one] using hh
  have hhalf := vaughanIntervalLength_half_lower hscale
  calc
    Y ≤ (rank : Real) := by linarith only [hYrank, hY]
    _ ≤ (rank : Real) ^ 2 := hrSq
    _ ≤ vaughanIntervalScale A rank / 2 := by linarith only [hH]
    _ ≤ _ := hhalf

/-- The actual-state count is positive after the literal small-pool
lower bound and equation-(11) loss are combined at the uniform effective rank. -/
theorem exists_vaughanActualState_count_positive :
    ∃ A Y : Real, 192 ≤ A ∧ 1 < Y ∧ ∀ (Q : Finset Nat),
      (∀ q ∈ Q, Nat.Prime q) → ∀ lower : Nat,
      0 < (primeStateAvoidingIndices Q lower
        (vaughanIntervalLength A (vaughanEffectiveRank A Y Q))).card := by
  obtain ⟨A₀, Y, hA₀, hY, hsmall⟩ := exists_vaughanSieve_smallPool_count_lower
  let A := max A₀ 192
  have hAA₀ : A₀ ≤ A := le_max_left _ _
  have hA192 : 192 ≤ A := le_max_right _ _
  refine ⟨A, Y, hA192, hY, ?_⟩
  intro Q hprime lower
  let rank := vaughanEffectiveRank A Y Q
  let h := vaughanIntervalLength A rank
  let X := vaughanSieveCutoff A (h : Real)
  have hr : vaughanRankThreshold A ≤ rank := vaughanEffectiveRank_threshold A Y Q
  have hcard : Q.card ≤ rank := vaughanEffectiveRank_card A Y Q
  obtain ⟨_hr0, _hu2, _hlogr, hscale⟩ := vaughanRankThreshold_data hA192 hr
  have hh : 0 < h := vaughanIntervalLength_pos hscale
  have hhY : Y ≤ (h : Real) := vaughanEffectiveRank_level_large hA192 (zero_le_one.trans hY.le) Q
  have hlogs := vaughanIntervalLength_log_bounds hA192 hr
  have hS := hsmall A h lower hAA₀ hhY hlogs.1
  have hX : 0 < X := vaughanSieveCutoff_pos A (by exact_mod_cast hh)
  have hcompare := primeStateAvoiding_full_realCutoff_lower
    (Q := Q) (X := X) (lower := lower) (length := h) hprime hX
  have hlossRank := vaughanEquationEleven_loss_absorbed hA192 hr
  have hfactor : 0 ≤ (h : Real) / X + 1 := by positivity
  have hlossCard : (Q.card : Real) * ((h : Real) / X + 1) ≤
      A * (h : Real) / Real.log (h : Real) ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hfactor).trans hlossRank
  have hpositive : (0 : Real) < (primeStateAvoidingIndices Q lower h).card := by
    change 2 * A * (h : Real) / Real.log (h : Real) ^ 2 <
      ((primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower h).card : Real) at hS
    change ((primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower h).card : Real) -
      (Q.card : Real) * ((h : Real) / X + 1) ≤
        ((primeStateAvoidingIndices Q lower h).card : Real) at hcompare
    have hremaining : A * (h : Real) / Real.log (h : Real) ^ 2 <
        ((primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower h).card : Real) -
          (Q.card : Real) * ((h : Real) / X + 1) := by
      apply (lt_sub_iff_add_lt).mpr
      have hpaid : A * (h : Real) / Real.log (h : Real) ^ 2 +
          (Q.card : Real) * ((h : Real) / X + 1) ≤
            A * (h : Real) / Real.log (h : Real) ^ 2 +
              A * (h : Real) / Real.log (h : Real) ^ 2 :=
        add_le_add le_rfl hlossCard
      have hpaid' : A * (h : Real) / Real.log (h : Real) ^ 2 +
          (Q.card : Real) * ((h : Real) / X + 1) ≤
            2 * A * (h : Real) / Real.log (h : Real) ^ 2 := by
        convert hpaid using 1 <;> ring
      exact hpaid'.trans_lt hS
    have hAterm : 0 < A * (h : Real) / Real.log (h : Real) ^ 2 := by
      have hlogpos : 0 < Real.log (h : Real) := by linarith only [hlogs.1, hA192]
      positivity
    exact hAterm.trans (hremaining.trans_le hcompare)
  exact_mod_cast hpositive

/-- Vaughan--Iwaniec polynomial every-interval bound for every literal
finite prime state. Bounded state sizes are handled by the effective rank,
not by a conditional or finite certificate. -/
theorem exists_vaughanPolynomial_primeStateCoprimeGapBound :
    ∃ A Y : Real, 192 ≤ A ∧ 1 < Y ∧ ∀ (Q : Finset Nat),
      (∀ q ∈ Q, Nat.Prime q) →
      let rank := vaughanEffectiveRank A Y Q
      let J := vaughanIntervalLength A rank
      PrimeStateCoprimeGapBound Q J ∧
        (J : Real) ≤ Real.exp (2 * A) * (rank : Real) ^ 2 *
          Real.log (2 * (rank : Real)) ^ 4 := by
  obtain ⟨A, Y, hA, hY, hcount⟩ := exists_vaughanActualState_count_positive
  refine ⟨A, Y, hA, hY, ?_⟩
  intro Q hprime
  let rank := vaughanEffectiveRank A Y Q
  let J := vaughanIntervalLength A rank
  have hr := vaughanEffectiveRank_threshold A Y Q
  have hscale := (vaughanRankThreshold_data hA hr).2.2.2
  have hJ : 0 < J := vaughanIntervalLength_pos hscale
  refine ⟨⟨hJ, ?_⟩, ?_⟩
  · intro lower
    have hcard := hcount Q hprime lower
    obtain ⟨index, hindex⟩ := Finset.card_pos.mp hcard
    have hdata := Finset.mem_filter.mp hindex
    let candidate := lower + 1 + index
    refine ⟨candidate, ?_, ?_, hdata.2⟩
    · dsimp [candidate]
      omega
    · have hindexLt := Finset.mem_range.mp hdata.1
      dsimp [candidate, J]
      omega
  · exact vaughanIntervalLength_upper A rank

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanPolynomialGapConsumer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

private theorem exists_vaughanPolynomial_gapParameters :
    ∃ parameters : Real × Real,
      192 ≤ parameters.1 ∧ 1 < parameters.2 ∧ ∀ (Q : Finset Nat),
        (∀ q ∈ Q, Nat.Prime q) →
        let rank := vaughanEffectiveRank parameters.1 parameters.2 Q
        let J := vaughanIntervalLength parameters.1 rank
        PrimeStateCoprimeGapBound Q J ∧
          (J : Real) ≤ Real.exp (2 * parameters.1) * (rank : Real) ^ 2 *
            Real.log (2 * (rank : Real)) ^ 4 := by
  obtain ⟨A, Y, hA, hY, hbound⟩ := exists_vaughanPolynomial_primeStateCoprimeGapBound
  exact ⟨(A, Y), hA, hY, hbound⟩

noncomputable def vaughanPolynomialGapParameters : Real × Real :=
  Classical.choose exists_vaughanPolynomial_gapParameters

def vaughanPolynomialPrimeStateGap (Q : Finset Nat) : Nat :=
  vaughanIntervalLength vaughanPolynomialGapParameters.1
    (vaughanEffectiveRank vaughanPolynomialGapParameters.1
      vaughanPolynomialGapParameters.2 Q)

theorem vaughanPolynomialGapParameters_spec :
    192 ≤ vaughanPolynomialGapParameters.1 ∧
      1 < vaughanPolynomialGapParameters.2 ∧ ∀ (Q : Finset Nat),
        (∀ q ∈ Q, Nat.Prime q) →
        let rank := vaughanEffectiveRank vaughanPolynomialGapParameters.1
          vaughanPolynomialGapParameters.2 Q
        let J := vaughanPolynomialPrimeStateGap Q
        PrimeStateCoprimeGapBound Q J ∧
          (J : Real) ≤ Real.exp (2 * vaughanPolynomialGapParameters.1) *
            (rank : Real) ^ 2 * Real.log (2 * (rank : Real)) ^ 4 := by
  simpa only [vaughanPolynomialPrimeStateGap] using!
    Classical.choose_spec exists_vaughanPolynomial_gapParameters

theorem vaughanPolynomial_primeStateCoprimeGapBound
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    PrimeStateCoprimeGapBound Q (vaughanPolynomialPrimeStateGap Q) :=
  (vaughanPolynomialGapParameters_spec.2.2 Q hprime).1

theorem vaughanPolynomialPrimeStateGap_upper
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanPolynomialPrimeStateGap Q : Real) ≤
      Real.exp (2 * vaughanPolynomialGapParameters.1) *
        (vaughanEffectiveRank vaughanPolynomialGapParameters.1
          vaughanPolynomialGapParameters.2 Q : Real) ^ 2 *
        Real.log (2 * (vaughanEffectiveRank vaughanPolynomialGapParameters.1
          vaughanPolynomialGapParameters.2 Q : Real)) ^ 4 :=
  (vaughanPolynomialGapParameters_spec.2.2 Q hprime).2

/-- The named polynomial gap is consumed by the existing literal
missing-prime multiplication, yielding the composite survivor used by
the two-pin geometry. -/
theorem exists_primeStateCompositeSurvivor_of_vaughanPolynomial
    {K lower : Nat} {Q : Finset Nat}
    (hcard : Q.card ≤ K) (hprime : ∀ q ∈ Q, Nat.Prime q)
    (hlower : Nat.nth Nat.Prime K ≤ lower) :
    ∃ survivor,
      lower < survivor ∧
      survivor ≤ lower + Nat.nth Nat.Prime K * vaughanPolynomialPrimeStateGap Q ∧
      Composite survivor ∧
      ∀ q ∈ Q, ¬q ∣ survivor :=
  exists_primeStateCompositeSurvivor_of_coprimeGap hcard hprime
    (vaughanPolynomial_primeStateCoprimeGapBound Q hprime) hlower

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-!
Literal safety of a composite support column.  This is the consumer needed
to turn the Vaughan missing-prime survivor into an entire safe segment over a
band whose prime divisors are contained in the actual state Q.
-/

theorem safePoint_of_composite_coprime {v y : Nat}
    (hv : 1 < v) (hy : 1 < y) (hcomp : Composite v)
    (hcop : Nat.Coprime v y) :
    SafePoint {x := v, y := y} := by
  exact ⟨hv, hy, hcop, Or.inl hcomp⟩

theorem corridor_coprime_of_state_avoids
    {Q : Finset Nat} {v y : Nat}
    (havoid : ∀ q ∈ Q, ¬ q ∣ v)
    (hstate : ∀ p, p.Prime → p ∣ y → p ∈ Q) :
    Nat.Coprime v y := by
  rw [← not_not (a := v.Coprime y), Nat.Prime.not_coprime_iff_dvd]
  push Not
  intro p hp hpv hpy
  exact havoid p (hstate p hp hpy) hpv

theorem safePoint_on_composite_support_column
    {Q : Finset Nat} {v lower B y : Nat}
    (hv : 1 < v) (hcomp : Composite v)
    (havoid : ∀ q ∈ Q, ¬ q ∣ v)
    (hlower : 1 < lower)
    (hyband : lower ≤ y ∧ y < lower + B)
    (hstate : ∀ p, p.Prime → p ∣ y → p ∈ Q) :
    SafePoint {x := v, y := y} := by
  apply safePoint_of_composite_coprime hv (by omega) hcomp
  exact corridor_coprime_of_state_avoids havoid hstate

theorem safe_segment_on_composite_support_column
    {Q : Finset Nat} {v lower B length : Nat}
    (hv : 1 < v) (hcomp : Composite v)
    (havoid : ∀ q ∈ Q, ¬ q ∣ v)
    (hlower : 1 < lower)
    (hstate : ∀ y, lower ≤ y → y < lower + B →
      ∀ p, p.Prime → p ∣ y → p ∈ Q)
    (hsegment : length < B) :
    ∀ i, i ≤ length →
      SafePoint {x := v, y := lower + i} := by
  intro i hi
  have hiB : i < B := lt_of_le_of_lt hi hsegment
  apply safePoint_on_composite_support_column hv hcomp havoid hlower
  · have hiB : i < B := lt_of_le_of_lt hi hsegment
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hiB _⟩
  · exact hstate (lower + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hiB _)

theorem vaughan_safe_segment_of_prime_state
    {Q : Finset Nat} {K xLower bandLower J B : Nat}
    (hcard : Q.card ≤ K) (hprime : ∀ q ∈ Q, q.Prime)
    (hgap : PrimeStateCoprimeGapBound Q J)
    (hK : Nat.nth Nat.Prime K ≤ xLower)
    (hxLower : 1 < xLower)
    (hbandLower : 1 < bandLower)
    (hstate : ∀ y, bandLower ≤ y → y < bandLower + B →
      ∀ p, p.Prime → p ∣ y → p ∈ Q) :
    ∃ v, xLower < v ∧ v ≤ xLower + Nat.nth Nat.Prime K * J ∧
      Composite v ∧ (∀ q ∈ Q, ¬q ∣ v) ∧
      (∀ i, i < B → SafePoint {x := v, y := bandLower + i}) := by
  obtain ⟨v, hvgt, hvle, hvcomp, hvavoid⟩ :=
    exists_primeStateCompositeSurvivor_of_coprimeGap
      hcard hprime hgap hK
  refine ⟨v, hvgt, hvle, hvcomp, hvavoid, ?_⟩
  intro i hi
  apply safePoint_on_composite_support_column
    (by omega) hvcomp hvavoid hbandLower
  · exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  · exact hstate (bandLower + i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBandState -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-! The canonical finite prime state for one literal band.  It is the union
of the actual prime-factor sets of the `B` band values; consequently the
support consumer receives its factor-containment hypothesis by construction,
not from a named or conditional premise. -/

def corridorBandPrimeFactors (lower B : ℕ) : Finset ℕ :=
  (Finset.range B).biUnion (fun i => (lower + i).primeFactors)

theorem mem_corridorBandPrimeFactors_of_dvd
    {lower B y p : ℕ} (hlower : 0 < lower)
    (hyLower : lower ≤ y) (hyUpper : y < lower + B)
    (hp : p.Prime) (hpy : p ∣ y) :
    p ∈ corridorBandPrimeFactors lower B := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hyLower
  have hiB : i < B := by omega
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_range.mpr hiB, ?_⟩
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, ?_⟩
  · simpa [hi] using hpy
  · subst y
    omega

theorem corridorBandPrimeFactors_state
    {lower B : ℕ} (hlower : 0 < lower) :
    ∀ y, lower ≤ y → y < lower + B →
      ∀ p, p.Prime → p ∣ y → p ∈ corridorBandPrimeFactors lower B := by
  intro y hyLower hyUpper p hp hpy
  exact mem_corridorBandPrimeFactors_of_dvd hlower hyLower hyUpper hp hpy

theorem prime_of_mem_corridorBandPrimeFactors
    {lower B p : ℕ} (hp : p ∈ corridorBandPrimeFactors lower B) :
    p.Prime := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
  exact Nat.prime_of_mem_primeFactors hpi

theorem dvd_of_mem_corridorBandPrimeFactors
    {lower B p : ℕ} (hp : p ∈ corridorBandPrimeFactors lower B) :
    ∃ i, i < B ∧ p ∣ lower + i := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
  exact ⟨i, Finset.mem_range.mp hi, Nat.dvd_of_mem_primeFactors hpi⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBandCard -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

/-! Quantitative finite-state facts that do not use a prime-counting
asymptotic.  They are the exact elementary part of the paper's estimate for
the set of prime factors of one finite band. -/

theorem two_pow_primeFactor_card_le {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  have hprodle : (∏ p ∈ n.primeFactors, p) ≤ n := by
    exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hpgt := (Nat.prime_of_mem_primeFactors hp).one_lt
        omega
  exact hprod.trans hprodle

theorem primeFactor_card_le_log {n : ℕ} (hn : 0 < n) :
    n.primeFactors.card ≤ Nat.log 2 n := by
  exact Nat.le_log_of_pow_le (by norm_num) (two_pow_primeFactor_card_le hn)

theorem corridorBandPrimeFactors_card_le
    {lower B : ℕ} (hlower : 0 < lower) :
    (corridorBandPrimeFactors lower B).card ≤
      ∑ i ∈ Finset.range B, Nat.log 2 (lower + i) := by
  apply le_trans (Finset.card_biUnion_le)
  apply Finset.sum_le_sum
  intro i hi
  exact primeFactor_card_le_log (by omega)

theorem corridorBandPrimeFactors_card_le_mul_log
    {lower B U : ℕ} (hlower : 0 < lower)
    (hU : ∀ i ∈ Finset.range B, lower + i ≤ U) :
    (corridorBandPrimeFactors lower B).card ≤ B * Nat.log 2 U := by
  calc
    (corridorBandPrimeFactors lower B).card ≤
        ∑ i ∈ Finset.range B, Nat.log 2 (lower + i) :=
      corridorBandPrimeFactors_card_le hlower
    _ ≤ ∑ i ∈ Finset.range B, Nat.log 2 U := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.log_mono (b := 2) (c := 2) (by norm_num) (by rfl)
        (hU i hi)
    _ = B * Nat.log 2 U := by simp [Nat.mul_comm]

theorem corridorBandPrimeFactors_card_le_mul_logb
    {lower B U : ℕ} (hlower : 0 < lower)
    (hU : ∀ i ∈ Finset.range B, lower + i ≤ U) :
    ((corridorBandPrimeFactors lower B).card : ℝ) ≤
      (B : ℝ) * Real.logb 2 (U : ℝ) := by
  have hcard := corridorBandPrimeFactors_card_le (B := B) hlower
  have hcardR : ((corridorBandPrimeFactors lower B).card : ℝ) ≤
      ((∑ i ∈ Finset.range B, Nat.log 2 (lower + i) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc
    ((corridorBandPrimeFactors lower B).card : ℝ) ≤
        ((∑ i ∈ Finset.range B, Nat.log 2 (lower + i) : ℕ) : ℝ) := hcardR
    _ = ∑ i ∈ Finset.range B, (Nat.log 2 (lower + i) : ℝ) := by
      rw [Nat.cast_sum]
    _ ≤ ∑ i ∈ Finset.range B, (Nat.log 2 U : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact_mod_cast
        (Nat.log_mono (b := 2) (c := 2) (by norm_num) (by rfl)
          (hU i hi))
    _ = (B : ℝ) * (Nat.log 2 U : ℝ) := by simp
    _ ≤ (B : ℝ) * Real.logb 2 (U : ℝ) := by
      apply mul_le_mul_of_nonneg_left (Real.natLog_le_logb U 2)
      positivity

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBandScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

def bandPrimeStateConstant : ℝ :=
  20000 * (Real.log 4 + 1) / Real.log 2

theorem bandPrimeStateConstant_pos : 0 < bandPrimeStateConstant := by
  unfold bandPrimeStateConstant
  positivity

/-- The paper's `k = O((log N)^3)` state-size estimate for any actual band
lying below `4N`. -/
theorem eventually_bandPrimeState_card_le :
    ∀ᶠ N : ℝ in atTop, ∀ lower : ℕ,
      1 < lower → lower + band N - 1 ≤ Nat.floor (4 * N) →
      (corridorBandPrimeFactors lower (band N)).card ≤
        Nat.ceil (bandPrimeStateConstant * ell N ^ 3) := by
  filter_upwards [eventually_large_domain] with N hdom
  intro lower hlower hupper
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hell : 1 ≤ ell N := hdom.2.1
  have hbandPos : 0 < band N := by
    unfold band
    have hpos : (0 : ℝ) < 10000 * ell N ^ 2 := by positivity
    exact Nat.ceil_pos.mpr hpos
  have hU : ∀ i ∈ Finset.range (band N),
      lower + i ≤ Nat.floor (4 * N) := by
    intro i hi
    have hiLt := Finset.mem_range.mp hi
    omega
  have hcard := corridorBandPrimeFactors_card_le_mul_logb
    (B := band N) (U := Nat.floor (4 * N)) (by omega) hU
  have hbandBound : (band N : ℝ) ≤ 20000 * ell N ^ 2 := by
    have hceil : (band N : ℝ) ≤ 10000 * ell N ^ 2 + 1 := by
      unfold band
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 * ell N ^ 2)).le
    have hsquare : (1 : ℝ) ≤ ell N ^ 2 := one_le_pow₀ hell
    linarith
  have hfloorPosNat : 0 < Nat.floor (4 * N) := by
    have hfour : (1 : ℝ) ≤ 4 * N := by nlinarith
    exact Nat.floor_pos.mpr hfour
  have hfloorPos : (0 : ℝ) < Nat.floor (4 * N) := by exact_mod_cast hfloorPosNat
  have hfloorLe : (Nat.floor (4 * N) : ℝ) ≤ 4 * N :=
    Nat.floor_le (by positivity)
  have hlogFloor : Real.log (Nat.floor (4 * N) : ℝ) ≤ Real.log (4 * N) :=
    Real.log_le_log hfloorPos hfloorLe
  have hlogFourN : Real.log (4 * N) = Real.log 4 + ell N := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hN.ne']
    rfl
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbBound : Real.logb 2 (Nat.floor (4 * N) : ℝ) ≤
      ((Real.log 4 + 1) / Real.log 2) * ell N := by
    unfold Real.logb
    rw [hlogFourN] at hlogFloor
    have hnum : Real.log 4 + ell N ≤ (Real.log 4 + 1) * ell N := by
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    have hdiv := div_le_div_of_nonneg_right (hlogFloor.trans hnum) hlogTwo.le
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
  have hlogbNonneg : 0 ≤ Real.logb 2 (Nat.floor (4 * N) : ℝ) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hfloorPosNat)) hlogTwo.le
  have hproduct := mul_le_mul hbandBound hlogbBound
    hlogbNonneg
    (by positivity : 0 ≤ 20000 * ell N ^ 2)
  have hreal : ((corridorBandPrimeFactors lower (band N)).card : ℝ) ≤
      bandPrimeStateConstant * ell N ^ 3 := by
    calc
      _ ≤ (band N : ℝ) * Real.logb 2 (Nat.floor (4 * N) : ℝ) := hcard
      _ ≤ (20000 * ell N ^ 2) *
          (((Real.log 4 + 1) / Real.log 2) * ell N) := hproduct
      _ = bandPrimeStateConstant * ell N ^ 3 := by
        unfold bandPrimeStateConstant
        ring
  have hceil : bandPrimeStateConstant * ell N ^ 3 ≤
      (Nat.ceil (bandPrimeStateConstant * ell N ^ 3) : ℝ) := Nat.le_ceil _
  exact_mod_cast hreal.trans hceil

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.VaughanPromotedComponentConfinement -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

def actualPromotedCompositeRadius (H J : Nat) : Nat :=
  Nat.nth Nat.Prime H * J

/-- The literal four-barrier geometry, parameterized only by the exact
prime-state coprime-gap contract that supplies its composite lines. -/
theorem exists_actualPromotedStarComponent_barrier_box_of_gap
    {R : Finset Nat} {anchor : LatticePoint} {H J : Nat}
    (hcard : R.card ≤ H)
    (hprime : ∀ q ∈ R, Nat.Prime q)
    (hgap : PrimeStateCoprimeGapBound R J)
    (hxLarge : Nat.nth Nat.Prime H + actualPromotedCompositeRadius H J + 1 ≤ anchor.x)
    (hyLarge : Nat.nth Nat.Prime H + actualPromotedCompositeRadius H J + 1 ≤ anchor.y) :
    ∃ west east south north,
      west < anchor.x ∧ anchor.x < east ∧
      south < anchor.y ∧ anchor.y < north ∧
      anchor.x ≤ west + actualPromotedCompositeRadius H J ∧
      east ≤ anchor.x + actualPromotedCompositeRadius H J ∧
      anchor.y ≤ south + actualPromotedCompositeRadius H J ∧
      north ≤ anchor.y + actualPromotedCompositeRadius H J ∧
      (∀ finish, ActualPromotedStarReachable R anchor finish →
        west < finish.x ∧ finish.x < east ∧
        south < finish.y ∧ finish.y < north) := by
  let radius := actualPromotedCompositeRadius H J
  let lowerX := anchor.x - radius - 1
  let lowerY := anchor.y - radius - 1
  have hnthX : Nat.nth Nat.Prime H ≤ lowerX := by
    dsimp [lowerX, radius] at hxLarge ⊢
    omega
  have hnthY : Nat.nth Nat.Prime H ≤ lowerY := by
    dsimp [lowerY, radius] at hyLarge ⊢
    omega
  have hnthAnchorX : Nat.nth Nat.Prime H ≤ anchor.x := by omega
  have hnthAnchorY : Nat.nth Nat.Prime H ≤ anchor.y := by omega
  obtain ⟨east, heastGt, heastLe, heastComposite, heastAvoids⟩ :=
    exists_primeStateCompositeSurvivor_of_coprimeGap hcard hprime hgap hnthAnchorX
  obtain ⟨west, hwestGt, hwestLe, hwestComposite, hwestAvoids⟩ :=
    exists_primeStateCompositeSurvivor_of_coprimeGap hcard hprime hgap hnthX
  obtain ⟨north, hnorthGt, hnorthLe, hnorthComposite, hnorthAvoids⟩ :=
    exists_primeStateCompositeSurvivor_of_coprimeGap hcard hprime hgap hnthAnchorY
  obtain ⟨south, hsouthGt, hsouthLe, hsouthComposite, hsouthAvoids⟩ :=
    exists_primeStateCompositeSurvivor_of_coprimeGap hcard hprime hgap hnthY
  have hwestLt : west < anchor.x := by
    change west ≤ lowerX + radius at hwestLe
    dsimp [lowerX, radius] at hwestLe hxLarge
    omega
  have hsouthLt : south < anchor.y := by
    change south ≤ lowerY + radius at hsouthLe
    dsimp [lowerY, radius] at hsouthLe hyLarge
    omega
  have hwestNear : anchor.x ≤ west + radius := by
    dsimp [lowerX, radius] at hwestGt hxLarge ⊢
    omega
  have hsouthNear : anchor.y ≤ south + radius := by
    dsimp [lowerY, radius] at hsouthGt hyLarge ⊢
    omega
  refine ⟨west, east, south, north,
    hwestLt, heastGt, hsouthLt, hnorthGt,
    hwestNear, heastLe, hsouthNear, hnorthLe, ?_⟩
  intro finish hreachable
  obtain ⟨walk, hwalkPromoted⟩ := hreachable
  have hfinishWest : west < finish.x := by
    by_contra hnot
    have hfinish : finish.x ≤ west := by omega
    obtain ⟨index, _hindex, hhit⟩ :=
      starWalk_hits_x_of_crosses_below walk hwestLt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index = verticalLinePoint west (walk.getVert index).y :=
      LatticePoint.ext hhit rfl
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_vertical hwestComposite hwestAvoids hpromoted
  have hfinishEast : finish.x < east := by
    by_contra hnot
    have hfinish : east ≤ finish.x := by omega
    obtain ⟨index, _hindex, hhit⟩ :=
      starWalk_hits_x_of_crosses_above walk heastGt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index = verticalLinePoint east (walk.getVert index).y :=
      LatticePoint.ext hhit rfl
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_vertical heastComposite heastAvoids hpromoted
  have hfinishSouth : south < finish.y := by
    by_contra hnot
    have hfinish : finish.y ≤ south := by omega
    obtain ⟨index, _hindex, hhit⟩ :=
      starWalk_hits_y_of_crosses_below walk hsouthLt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index = horizontalLinePoint (walk.getVert index).x south :=
      LatticePoint.ext rfl hhit
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_horizontal hsouthComposite hsouthAvoids hpromoted
  have hfinishNorth : finish.y < north := by
    by_contra hnot
    have hfinish : north ≤ finish.y := by omega
    obtain ⟨index, _hindex, hhit⟩ :=
      starWalk_hits_y_of_crosses_above walk hnorthGt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index = horizontalLinePoint (walk.getVert index).x north :=
      LatticePoint.ext rfl hhit
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_horizontal hnorthComposite hnorthAvoids hpromoted
  exact ⟨hfinishWest, hfinishEast, hfinishSouth, hfinishNorth⟩

theorem actualPromotedStarReachable_mem_latticeWindow_of_gap
    {R : Finset Nat} {anchor finish : LatticePoint} {H J : Nat}
    (hcard : R.card ≤ H) (hprime : ∀ q ∈ R, Nat.Prime q)
    (hgap : PrimeStateCoprimeGapBound R J)
    (hxLarge : Nat.nth Nat.Prime H + actualPromotedCompositeRadius H J + 1 ≤ anchor.x)
    (hyLarge : Nat.nth Nat.Prime H + actualPromotedCompositeRadius H J + 1 ≤ anchor.y)
    (hreachable : ActualPromotedStarReachable R anchor finish) :
    finish ∈ latticeWindow anchor (actualPromotedCompositeRadius H J) := by
  obtain ⟨west, east, south, north,
      hwest, heast, hsouth, hnorth,
      hwestNear, heastNear, hsouthNear, hnorthNear, hbox⟩ :=
    exists_actualPromotedStarComponent_barrier_box_of_gap
      hcard hprime hgap hxLarge hyLarge
  have hfinish := hbox finish hreachable
  apply mem_latticeWindow.mpr
  exact ⟨by omega, by omega, by omega, by omega⟩

def vaughanPromotedComponentRadius (H : Nat) (R : Finset Nat) : Nat :=
  actualPromotedCompositeRadius H (vaughanPolynomialPrimeStateGap R)

theorem actualPromotedStarReachable_mem_vaughanWindow
    {R : Finset Nat} {anchor finish : LatticePoint} {H : Nat}
    (hcard : R.card ≤ H) (hprime : ∀ q ∈ R, Nat.Prime q)
    (hxLarge : Nat.nth Nat.Prime H + vaughanPromotedComponentRadius H R + 1 ≤ anchor.x)
    (hyLarge : Nat.nth Nat.Prime H + vaughanPromotedComponentRadius H R + 1 ≤ anchor.y)
    (hreachable : ActualPromotedStarReachable R anchor finish) :
    finish ∈ latticeWindow anchor (vaughanPromotedComponentRadius H R) := by
  exact actualPromotedStarReachable_mem_latticeWindow_of_gap hcard hprime
    (vaughanPolynomial_primeStateCoprimeGapBound R hprime) hxLarge hyLarge hreachable

theorem vaughanPromotedComponent_window_card_le (anchor : LatticePoint) (H : Nat)
    (R : Finset Nat) :
    (latticeWindow anchor (vaughanPromotedComponentRadius H R)).card ≤
      (2 * vaughanPromotedComponentRadius H R + 1) ^ 2 :=
  latticeWindow_card_le anchor _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanPrimorialLower -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology Asymptotics


theorem eventually_chebyshevTheta_ge_half :
    ∀ᶠ n : Nat in atTop, (n : Real) / 2 ≤ Chebyshev.theta n := by
  obtain ⟨a, A, X₀, ha, hA, hX₀, herr⟩ := exists_taoTheta_root_log_error
  have hdecay := (tendsto_iwaniecRootLogDecay ha).const_mul A
  simp only [mul_zero] at hdecay
  have hdecayNat := hdecay.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (Nat.ceil X₀),
    hdecayNat.eventually (Iio_mem_nhds (show (0 : Real) < 1 / 2 by norm_num))]
    with n hn hsmall
  have hcast : X₀ ≤ (n : Real) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast hn)
  have hraw := herr n hcast
  have hlower := (abs_le.mp hraw).1
  have hn0 : (0 : Real) ≤ n := Nat.cast_nonneg n
  have hscaled := mul_le_mul_of_nonneg_right hsmall.le hn0
  simp only [Function.comp_apply] at hscaled
  unfold iwaniecRootLogDecay at hsmall hscaled
  nlinarith only [hlower, hscaled]

theorem eventually_exp_half_le_primorial :
    ∀ᶠ n : Nat in atTop, Real.exp ((n : Real) / 2) ≤ (primorial n : Real) := by
  filter_upwards [eventually_chebyshevTheta_ge_half] with n htheta
  have hlog : (n : Real) / 2 ≤ Real.log (primorial n : Real) := by
    simpa only [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] using htheta
  have hh := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by exact_mod_cast primorial_pos n)] at hh
  exact hh

/-- Every fixed shifted degree-six polynomial is eventually dominated
by exp(n/4), in the natural rank variable used by the gap comparison. -/
theorem eventually_shifted_sixth_le_exp_quarter (C D : Real)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ n : Nat in atTop,
      D * ((n : Real) + C) ^ 6 ≤ Real.exp ((n : Real) / 4) := by
  let E := D * (C + 1) ^ 6
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlim := (isLittleO_pow_exp_pos_mul_atTop 6
    (b := (1 / 4 : Real)) (by norm_num)).const_mul_left E
  have hnat := hlim.comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [hnat.bound one_pos, eventually_ge_atTop (1 : Nat)] with n hbound hn
  have hnR : (1 : Real) ≤ n := by exact_mod_cast hn
  have hshift : (n : Real) + C ≤ (C + 1) * n := by
    nlinarith only [hnR, hC]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n : Real) + C) hshift 6
  have hscaled := mul_le_mul_of_nonneg_left hpow hD
  have hbound' : E * (n : Real) ^ 6 ≤ Real.exp ((1 / 4 : Real) * n) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (mul_nonneg hE (pow_nonneg (Nat.cast_nonneg n) 6)),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] using hbound
  calc
    _ ≤ D * ((C + 1) * (n : Real)) ^ 6 := hscaled
    _ = E * (n : Real) ^ 6 := by dsimp [E]; ring
    _ ≤ _ := by
      have hexp : (1 / 4 : Real) * (n : Real) = (n : Real) / 4 := by ring
      rwa [hexp] at hbound'

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.NthPrimeLogarithmic -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


/-- The logarithmic nth-prime bound used in the paper's support-column
estimate.  It is derived from the already kernel-checked eventual lower bound
`theta(x) ≥ x/2`, rather than inserted as a literature premise. -/
theorem eventually_nthPrime_le_ceil_sixteen_mul_log :
    ∀ᶠ n : ℕ in atTop,
      Nat.nth Nat.Prime n ≤
        Nat.ceil (16 * ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ)) := by
  obtain ⟨Ntheta, htheta⟩ := Filter.eventually_atTop.1 eventually_chebyshevTheta_ge_half
  filter_upwards [eventually_ge_atTop (max 16 Ntheta)] with n hn
  let m : ℕ := n + 1
  let A : ℝ := 16 * (m : ℝ) * Real.log (m : ℝ)
  let x : ℕ := Nat.ceil A
  have hm17 : 17 ≤ m := by dsimp [m]; omega
  have hmPos : 0 < m := by omega
  have hmRPos : (0 : ℝ) < m := by exact_mod_cast hmPos
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlogmPos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlogmOne : 1 ≤ Real.log (m : ℝ) := by
    apply (Real.le_log_iff_exp_le hmRPos).2
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ m by omega))
  have hAZero : 0 ≤ A := by dsimp [A]; positivity
  have hAx : A ≤ (x : ℝ) := by
    dsimp [x]
    exact Nat.le_ceil A
  have hxUpper : (x : ℝ) ≤ A + 1 := by
    dsimp [x]
    exact (Nat.ceil_lt_add_one hAZero).le
  have hlogmLeM : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmRPos
    linarith
  have hxSquare : (x : ℝ) ≤ 17 * (m : ℝ) ^ 2 := by
    calc
      (x : ℝ) ≤ A + 1 := hxUpper
      _ ≤ 16 * (m : ℝ) * (m : ℝ) + 1 := by
        dsimp [A]
        nlinarith
      _ ≤ 17 * (m : ℝ) ^ 2 := by nlinarith
  have hmLeXReal : (m : ℝ) ≤ x := by
    have hmLeA : (m : ℝ) ≤ A := by
      dsimp [A]
      nlinarith
    exact hmLeA.trans hAx
  have hmLeX : m ≤ x := by exact_mod_cast hmLeXReal
  have hNthetaX : Ntheta ≤ x := by
    have hNthetaN : Ntheta ≤ n := (le_max_right 16 Ntheta).trans hn
    omega
  have hxPos : (0 : ℝ) < x := by exact_mod_cast (hmPos.trans_le hmLeX)
  have hlog17Le : Real.log (17 : ℝ) ≤ Real.log (m : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm17)
  have hlogSquare : Real.log (17 * (m : ℝ) ^ 2) =
      Real.log 17 + 2 * Real.log (m : ℝ) := by
    rw [Real.log_mul (by norm_num : (17 : ℝ) ≠ 0)
      (pow_ne_zero 2 hmRPos.ne'), Real.log_pow]
    norm_num
  have hlogX : Real.log (x : ℝ) ≤ 3 * Real.log (m : ℝ) := by
    have hmono := Real.log_le_log hxPos hxSquare
    rw [hlogSquare] at hmono
    linarith
  have hthetaLower := htheta x hNthetaX
  have hthetaUpper := Chebyshev.theta_le_pi_mul_log x
  have hprimeCount : m ≤ Nat.primeCounting x := by
    by_contra hnot
    have hpiLt : Nat.primeCounting x < m := Nat.lt_of_not_ge hnot
    have hpiLtR : (Nat.primeCounting x : ℝ) < (m : ℝ) := by
      exact_mod_cast hpiLt
    have hlogXNonneg : 0 ≤ Real.log (x : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ x from (show 1 ≤ m by omega).trans hmLeX))
    have hupper1 : (Nat.primeCounting x : ℝ) * Real.log (x : ℝ) ≤
        (Nat.primeCounting x : ℝ) * (3 * Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogX (by positivity)
    have hupper2 : (Nat.primeCounting x : ℝ) * (3 * Real.log (m : ℝ)) <
        (m : ℝ) * (3 * Real.log (m : ℝ)) :=
      mul_lt_mul_of_pos_right hpiLtR (by positivity)
    have hthetaStrict : Chebyshev.theta (x : ℝ) <
        3 * (m : ℝ) * Real.log (m : ℝ) := by
      calc
        _ ≤ (Nat.primeCounting x : ℝ) * Real.log (x : ℝ) := hthetaUpper
        _ ≤ (Nat.primeCounting x : ℝ) * (3 * Real.log (m : ℝ)) := hupper1
        _ < (m : ℝ) * (3 * Real.log (m : ℝ)) := hupper2
        _ = 3 * (m : ℝ) * Real.log (m : ℝ) := by ring
    have hAhalf : 8 * (m : ℝ) * Real.log (m : ℝ) ≤ (x : ℝ) / 2 := by
      dsimp [A] at hAx
      linarith
    have hcontr : 8 * (m : ℝ) * Real.log (m : ℝ) <
        3 * (m : ℝ) * Real.log (m : ℝ) :=
      (hAhalf.trans hthetaLower).trans_lt hthetaStrict
    nlinarith
  have hcount : n < Nat.count Nat.Prime (x + 1) := by
    change n < Nat.primeCounting x
    dsimp [m] at hprimeCount
    omega
  have hnth := Nat.nth_lt_of_lt_count hcount
  dsimp [x, A, m] at hnth ⊢
  omega

/-- A global fixedValue form, obtained by absorbing the finitely many indices
before the eventual logarithmic estimate. -/
theorem exists_nthPrime_le_const_mul_succ_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (Nat.nth Nat.Prime n : ℝ) ≤
        C * (n + 1 : ℕ) * Real.log (n + 2 : ℕ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    eventually_nthPrime_le_ceil_sixteen_mul_log
  let logTwo : ℝ := Real.log 2
  let Cbig : ℝ := 16 + 1 / logTwo
  let Csmall : ℝ := (Nat.nth Nat.Prime N₀ : ℝ) / logTwo
  let C : ℝ := max Cbig Csmall
  have hlogTwo : 0 < logTwo := by
    dsimp [logTwo]
    exact Real.log_pos (by norm_num)
  have hCbig : 0 < Cbig := by dsimp [Cbig]; positivity
  have hC : 0 < C := hCbig.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n
  let base : ℝ := (n + 1 : ℕ) * Real.log (n + 2 : ℕ)
  have hlogMono : logTwo ≤ Real.log (n + 2 : ℕ) := by
    dsimp [logTwo]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  have hlogNonneg : 0 ≤ Real.log (n + 2 : ℕ) := hlogTwo.le.trans hlogMono
  have hbase : logTwo ≤ base := by
    dsimp [base]
    have hnOne : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    nlinarith
  have hbaseNonneg : 0 ≤ base := hlogTwo.le.trans hbase
  by_cases hn : N₀ ≤ n
  · have hnth := hN₀ n hn
    let A : ℝ := 16 * ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ)
    have hAZero : 0 ≤ A := by
      dsimp [A]
      have hlog : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_natCast_nonneg _
      positivity
    have hnthNat : Nat.nth Nat.Prime n ≤ Nat.ceil A := by
      simpa [A] using hnth
    have hnthR : (Nat.nth Nat.Prime n : ℝ) ≤ (Nat.ceil A : ℝ) := by
      exact_mod_cast hnthNat
    have hceil : (Nat.ceil A : ℝ) ≤ A + 1 :=
      (Nat.ceil_lt_add_one hAZero).le
    have hlogSucc : Real.log (n + 1 : ℕ) ≤ Real.log (n + 2 : ℕ) := by
      exact Real.log_le_log (by positivity) (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))
    have hA : A ≤ 16 * base := by
      dsimp [A, base]
      nlinarith
    have hone : (1 : ℝ) ≤ (1 / logTwo) * base := by
      calc
        (1 : ℝ) ≤ base / logTwo :=
          (le_div_iff₀ hlogTwo).2 (by simpa only [one_mul] using hbase)
        _ = (1 / logTwo) * base := by field_simp [hlogTwo.ne']
    have hbig : A + 1 ≤ Cbig * base := by
      dsimp [Cbig]
      calc
        A + 1 ≤ 16 * base + (1 / logTwo) * base := add_le_add hA hone
        _ = (16 + 1 / logTwo) * base := by ring
    calc
      (Nat.nth Nat.Prime n : ℝ) ≤ A + 1 := hnthR.trans hceil
      _ ≤ Cbig * base := hbig
      _ ≤ C * base :=
        mul_le_mul_of_nonneg_right (le_max_left Cbig Csmall) hbaseNonneg
      _ = C * (n + 1 : ℕ) * Real.log (n + 2 : ℕ) := by
        dsimp [base]
        ring
  · have hnlt : n < N₀ := Nat.lt_of_not_ge hn
    have hnthMono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime N₀ :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (Nat.le_of_lt hnlt)
    have hnthMonoR : (Nat.nth Nat.Prime n : ℝ) ≤
        (Nat.nth Nat.Prime N₀ : ℝ) := by exact_mod_cast hnthMono
    have hsmall : (Nat.nth Nat.Prime N₀ : ℝ) ≤ Csmall * base := by
      dsimp [Csmall]
      have hscaled := mul_le_mul_of_nonneg_left hbase
        (by positivity : (0 : ℝ) ≤ (Nat.nth Nat.Prime N₀ : ℝ) / logTwo)
      field_simp [hlogTwo.ne'] at hscaled ⊢
      nlinarith
    calc
      (Nat.nth Nat.Prime n : ℝ) ≤ (Nat.nth Nat.Prime N₀ : ℝ) := hnthMonoR
      _ ≤ Csmall * base := hsmall
      _ ≤ C * base :=
        mul_le_mul_of_nonneg_right (le_max_right Cbig Csmall) hbaseNonneg
      _ = C * (n + 1 : ℕ) * Real.log (n + 2 : ℕ) := by
        dsimp [base]
        ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanSupportRadiusLogarithmic -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Uniform source-faithful envelope for the horizontal support distance.
The exponent is cubic in the state size, with the fifth logarithm retained;
this is the strength required by the paper's `log(N)^11` support scale. -/
theorem exists_vaughan_support_product_cubic_log_bound :
    ∃ C : ℝ, ∃ c : ℕ, 0 < C ∧ ∀ (M : ℕ) (R : Finset ℕ),
      R.card ≤ M → (∀ q ∈ R, q.Prime) →
      ((Nat.nth Nat.Prime R.card * vaughanPolynomialPrimeStateGap R + 1 : ℕ) : ℝ) ≤
        C * (M + 1 : ℕ) * (M + c + 2 : ℕ) ^ 2 *
          Real.log (M + c + 2 : ℕ) ^ 5 := by
  obtain ⟨Cp, hCp, hpAll⟩ := exists_nthPrime_le_const_mul_succ_log
  let A := vaughanPolynomialGapParameters.1
  let Y := vaughanPolynomialGapParameters.2
  let c : ℕ := vaughanRankThreshold A + Nat.ceil (2 * Y) + 1
  let logTwo : ℝ := Real.log 2
  let Cmain : ℝ := 16 * Cp * Real.exp (2 * A)
  let Cunit : ℝ := 1 / (4 * logTwo ^ 5)
  let C : ℝ := Cmain + Cunit
  have hlogTwo : 0 < logTwo := by
    dsimp [logTwo]
    exact Real.log_pos (by norm_num)
  have hCmain : 0 < Cmain := by dsimp [Cmain]; positivity
  have hCunit : 0 < Cunit := by dsimp [Cunit]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, c, hC, ?_⟩
  intro M R hcard hprime
  let rank := vaughanEffectiveRank A Y R
  let S : ℝ := (M + c + 2 : ℕ)
  let base : ℝ := (M + 1 : ℕ) * S ^ 2 * Real.log S ^ 5
  have hrankPos : 0 < rank :=
    (vaughanRankThreshold_data vaughanPolynomialGapParameters_spec.1
      (vaughanEffectiveRank_threshold A Y R)).1
  have hrank : rank ≤ M + c := by
    dsimp [rank, vaughanEffectiveRank, c]
    omega
  have hSgeTwo : (2 : ℝ) ≤ S := by
    dsimp [S]
    exact_mod_cast (show 2 ≤ M + c + 2 by omega)
  have hSPos : 0 < S := zero_lt_two.trans_le hSgeTwo
  have hlogS : 0 < Real.log S := Real.log_pos (one_lt_two.trans_le hSgeTwo)
  have hrankS : (rank : ℝ) ≤ S := by
    dsimp [S]
    exact_mod_cast (hrank.trans (show M + c ≤ M + c + 2 by omega))
  have hlogCard : Real.log (R.card + 2 : ℕ) ≤ Real.log S := by
    apply Real.log_le_log (by positivity)
    dsimp [S]
    exact_mod_cast (show R.card + 2 ≤ M + c + 2 by omega)
  have hpRaw := hpAll R.card
  have hp : (Nat.nth Nat.Prime R.card : ℝ) ≤
      Cp * (M + 1 : ℕ) * Real.log S := by
    have hfirst : ((R.card + 1 : ℕ) : ℝ) ≤ (M + 1 : ℕ) := by
      exact_mod_cast (show R.card + 1 ≤ M + 1 by omega)
    have hlogCardNonneg : 0 ≤ Real.log (R.card + 2 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ R.card + 2 by omega))
    have hstep := mul_le_mul hfirst hlogCard hlogCardNonneg (by positivity)
    have hscaled := mul_le_mul_of_nonneg_left hstep hCp.le
    exact hpRaw.trans (by simpa only [mul_assoc] using hscaled)
  have htwoRank : (2 : ℝ) * rank ≤ S ^ 2 := by
    have hr0 : (0 : ℝ) ≤ rank := by positivity
    have hstep := mul_le_mul_of_nonneg_left hrankS (by norm_num : (0 : ℝ) ≤ 2)
    have htwoS : 2 * S ≤ S ^ 2 := by nlinarith
    exact hstep.trans htwoS
  have hlogRank : Real.log (2 * (rank : ℝ)) ≤ 2 * Real.log S := by
    have hmono := Real.log_le_log (by positivity : (0 : ℝ) < 2 * rank) htwoRank
    rw [Real.log_pow] at hmono
    norm_num at hmono ⊢
    exact hmono
  have hlogRankNonneg : 0 ≤ Real.log (2 * (rank : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * rank by omega))
  have hlogPow := pow_le_pow_left₀ hlogRankNonneg hlogRank 4
  have hrankPow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ rank) hrankS 2
  have hJsource := vaughanPolynomialPrimeStateGap_upper R hprime
  have hJ : (vaughanPolynomialPrimeStateGap R : ℝ) ≤
      16 * Real.exp (2 * A) * S ^ 2 * Real.log S ^ 4 := by
    calc
      _ ≤ Real.exp (2 * A) * (rank : ℝ) ^ 2 *
          Real.log (2 * (rank : ℝ)) ^ 4 := hJsource
      _ ≤ Real.exp (2 * A) * S ^ 2 * (2 * Real.log S) ^ 4 := by
        gcongr
      _ = 16 * Real.exp (2 * A) * S ^ 2 * Real.log S ^ 4 := by ring
  have hproduct : (Nat.nth Nat.Prime R.card : ℝ) *
      (vaughanPolynomialPrimeStateGap R : ℝ) ≤ Cmain * base := by
    have hmul := mul_le_mul hp hJ (by positivity)
      (by positivity : (0 : ℝ) ≤ Cp * (M + 1 : ℕ) * Real.log S)
    dsimp [Cmain, base]
    calc
      _ ≤ (Cp * (M + 1 : ℕ) * Real.log S) *
          (16 * Real.exp (2 * A) * S ^ 2 * Real.log S ^ 4) := hmul
      _ = _ := by ring
  have hbaseLower : 4 * logTwo ^ 5 ≤ base := by
    have hlogTwoS : logTwo ≤ Real.log S := by
      dsimp [logTwo]
      exact Real.log_le_log (by norm_num) hSgeTwo
    have hlogPowLower := pow_le_pow_left₀ hlogTwo.le hlogTwoS 5
    have hMS : (4 : ℝ) ≤ (M + 1 : ℕ) * S ^ 2 := by
      have hMOne : (1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast (show 1 ≤ M + 1 by omega)
      nlinarith
    dsimp [base]
    nlinarith [mul_le_mul hMS hlogPowLower (pow_nonneg hlogTwo.le 5) (by positivity : (0 : ℝ) ≤ (M + 1 : ℕ) * S ^ 2)]
  have hone : (1 : ℝ) ≤ Cunit * base := by
    dsimp [Cunit]
    have hden : 0 < 4 * logTwo ^ 5 := by positivity
    calc
      (1 : ℝ) ≤ base / (4 * logTwo ^ 5) :=
        (le_div_iff₀ hden).2 (by simpa only [one_mul] using hbaseLower)
      _ = (1 / (4 * logTwo ^ 5)) * base := by field_simp [hden.ne']
  have hcast : ((Nat.nth Nat.Prime R.card *
      vaughanPolynomialPrimeStateGap R + 1 : ℕ) : ℝ) =
      (Nat.nth Nat.Prime R.card : ℝ) *
        (vaughanPolynomialPrimeStateGap R : ℝ) + 1 := by norm_num
  rw [hcast]
  have hsum := add_le_add hproduct hone
  dsimp [C] at hsum ⊢
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorLocalizedCrossing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-!
Local geometric consumer for Proposition 5.2. The use of the generic
Chebyshev star walk and its coordinate-hitting lemmas is independent of the
archived promoted-component route: the only predicate on walk vertices here
is `¬ SafePoint`.
-/

def CorridorBad (p : LatticePoint) : Prop := ¬ SafePoint p

def CorridorBandPoint (lower B : Nat) (p : LatticePoint) : Prop :=
  lower ≤ p.y ∧ p.y < lower + B

theorem corridor_bad_walk_hit_west_contradiction
    {lower B west : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower B {x := west, y := y} →
      SafePoint {x := west, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstart : west < start.x) (hfinish : finish.x ≤ west)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) : False := by
  obtain ⟨index, hindex, hhit⟩ := starWalk_hits_x_of_crosses_below walk hstart hfinish
  have hmem := walk.getVert_mem_support index
  have hbandHit := hband _ hmem
  have hsafe := safeWest (walk.getVert index).y (by
    exact ⟨hhit ▸ hbandHit.1, hhit ▸ hbandHit.2⟩)
  have hbadHit := hbad _ hmem
  have heq : walk.getVert index = {x := west, y := (walk.getVert index).y} :=
    LatticePoint.ext hhit rfl
  rw [heq] at hbadHit
  exact hbadHit hsafe

theorem corridor_bad_walk_hit_east_contradiction
    {lower B east : Nat}
    (safeEast : ∀ y, CorridorBandPoint lower B {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstart : start.x < east) (hfinish : east ≤ finish.x)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) : False := by
  obtain ⟨index, hindex, hhit⟩ := starWalk_hits_x_of_crosses_above walk hstart hfinish
  have hmem := walk.getVert_mem_support index
  have hbandHit := hband _ hmem
  have hsafe := safeEast (walk.getVert index).y (by
    exact ⟨hhit ▸ hbandHit.1, hhit ▸ hbandHit.2⟩)
  have hbadHit := hbad _ hmem
  have heq : walk.getVert index = {x := east, y := (walk.getVert index).y} :=
    LatticePoint.ext hhit rfl
  rw [heq] at hbadHit
  exact hbadHit hsafe

theorem corridor_bad_walk_horizontal_span
    {lower B west east : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower B {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower B {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∀ i, i ≤ walk.length → west < (walk.getVert i).x ∧
      (walk.getVert i).x < east := by
  intro i hi
  have hmem := walk.getVert_mem_support i
  constructor
  · by_contra hnot
    have hle : (walk.getVert i).x ≤ west := by omega
    have hmem := walk.getVert_mem_support i
    exact corridor_bad_walk_hit_west_contradiction safeWest
      (walk.takeUntil (walk.getVert i) hmem) hstartWest hle
      (fun p hp => hband p ((walk.support_takeUntil_subset hmem) hp))
      (fun p hp => hbad p ((walk.support_takeUntil_subset hmem) hp))
  · by_contra hnot
    have hge : east ≤ (walk.getVert i).x := by omega
    have hmem := walk.getVert_mem_support i
    exact corridor_bad_walk_hit_east_contradiction safeEast
      (walk.takeUntil (walk.getVert i) hmem) hstartEast hge
      (fun p hp => hband p ((walk.support_takeUntil_subset hmem) hp))
      (fun p hp => hbad p ((walk.support_takeUntil_subset hmem) hp))

theorem corridor_bad_walk_offset_bound_general
    {lower bandWidth west east horizontalGap : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower bandWidth {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower bandWidth {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower bandWidth p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + horizontalGap)
    (heastNear : east ≤ start.x + horizontalGap) :
    ∀ i, i ≤ walk.length →
      Nat.dist (walk.getVert i).x start.x ≤ 2 * horizontalGap := by
  intro i hi
  obtain ⟨hwest, heast⟩ := corridor_bad_walk_horizontal_span
    safeWest safeEast walk hstartWest hstartEast hwestEast hband hbad i hi
  rcases le_total (walk.getVert i).x start.x with hle | hge
  · rw [Nat.dist_eq_sub_of_le hle]
    have : (walk.getVert i).x ≥ west + 1 := by omega
    omega
  · rw [Nat.dist_eq_sub_of_le_right hge]
    have : (walk.getVert i).x ≤ east - 1 := by omega
    omega

theorem corridor_bad_walk_offset_bound
    {lower B west east : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower B {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower B {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower B p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + B) (heastNear : east ≤ start.x + B) :
    ∀ i, i ≤ walk.length →
      Nat.dist (walk.getVert i).x start.x ≤ 2 * B := by
  intro i hi
  obtain ⟨hwest, heast⟩ := corridor_bad_walk_horizontal_span
    safeWest safeEast walk hstartWest hstartEast hwestEast hband hbad i hi
  rcases le_total (walk.getVert i).x start.x with hle | hge
  · rw [Nat.dist_eq_sub_of_le hle]
    have : (walk.getVert i).x ≥ west + 1 := by omega
    omega
  · rw [Nat.dist_eq_sub_of_le_right hge]
    have : (walk.getVert i).x ≤ east - 1 := by omega
    omega

theorem corridor_bad_walk_support_offset_bound
    {lower bandWidth west east horizontalGap : Nat}
    (safeWest : ∀ y, CorridorBandPoint lower bandWidth {x := west, y := y} →
      SafePoint {x := west, y := y})
    (safeEast : ∀ y, CorridorBandPoint lower bandWidth {x := east, y := y} →
      SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower bandWidth p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + horizontalGap)
    (heastNear : east ≤ start.x + horizontalGap) :
    ∀ p, p ∈ walk.support → Nat.dist p.x start.x ≤ 2 * horizontalGap := by
  intro p hp
  obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
  have hklen : k ≤ walk.length := by
    have hklt : k < walk.support.length := hk
    simpa [SimpleGraph.Walk.length_support] using hklt
  have hget : walk.getVert k = p := by
    rw [walk.getVert_eq_support_getElem hklen]
    exact hkp
  rw [← hget]
  exact corridor_bad_walk_offset_bound_general safeWest safeEast walk hstartWest
    hstartEast hwestEast hband hbad hwestNear heastNear k hklen

theorem corridor_bad_walk_support_band_distance
    {lower B : Nat} {start finish p : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hband : ∀ q, q ∈ walk.support → CorridorBandPoint lower B q)
    (hp : p ∈ walk.support) :
    Nat.dist p.y start.y ≤ B := by
  have hpBand := hband p hp
  have hstartBand := hband start (by simp)
  rcases hpBand with ⟨hpLower, hpUpper⟩
  rcases hstartBand with ⟨hstartLower, hstartUpper⟩
  rcases le_total p.y start.y with hle | hge
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hge]
    omega

theorem corridor_bad_walk_support_span
    {lower bandWidth west east horizontalGap : Nat}
    (safeWest : ∀ y,
      CorridorBandPoint lower bandWidth {x := west, y := y} →
        SafePoint {x := west, y := y})
    (safeEast : ∀ y,
      CorridorBandPoint lower bandWidth {x := east, y := y} →
        SafePoint {x := east, y := y})
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hstartWest : west < start.x) (hstartEast : start.x < east)
    (hwestEast : west < east)
    (hband : ∀ p, p ∈ walk.support → CorridorBandPoint lower bandWidth p)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p)
    (hwestNear : start.x ≤ west + horizontalGap)
    (heastNear : east ≤ start.x + horizontalGap)
    {p : LatticePoint} (hp : p ∈ walk.support) :
    Nat.dist p.x start.x ≤ 2 * horizontalGap ∧
      Nat.dist p.y start.y ≤ bandWidth := by
  constructor
  · exact corridor_bad_walk_support_offset_bound safeWest safeEast walk
      hstartWest hstartEast hwestEast hband hbad hwestNear heastNear p hp
  · exact corridor_bad_walk_support_band_distance walk hband hp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorSupportColumns -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-! Exact two-sided support-column producer for the paper's finite band. -/

theorem exists_vaughan_safe_support_columns
    {bandLower B x K J D : ℕ}
    (hbandLower : 1 < bandLower)
    (hcard : (corridorBandPrimeFactors bandLower B).card ≤ K)
    (hgap : PrimeStateCoprimeGapBound
      (corridorBandPrimeFactors bandLower B) J)
    (hleft : Nat.nth Nat.Prime K + Nat.nth Nat.Prime K * J + 2 ≤ x)
    (hD : Nat.nth Nat.Prime K * J + 1 ≤ D) :
    ∃ west east : ℕ,
      west < x ∧ x < east ∧ west < east ∧
      x ≤ west + D ∧ east ≤ x + D ∧
      (∀ y, CorridorBandPoint bandLower B {x := west, y := y} →
        SafePoint {x := west, y := y}) ∧
      (∀ y, CorridorBandPoint bandLower B {x := east, y := y} →
        SafePoint {x := east, y := y}) := by
  let Q := corridorBandPrimeFactors bandLower B
  let gap := Nat.nth Nat.Prime K * J
  let leftBase := x - gap - 1
  have hprime : ∀ q ∈ Q, q.Prime := by
    intro q hq
    exact prime_of_mem_corridorBandPrimeFactors hq
  have hstate : ∀ y, bandLower ≤ y → y < bandLower + B →
      ∀ p, p.Prime → p ∣ y → p ∈ Q := by
    exact corridorBandPrimeFactors_state (by omega)
  have hnthPrime : (Nat.nth Nat.Prime K).Prime := Nat.prime_nth_prime K
  have hleftK : Nat.nth Nat.Prime K ≤ leftBase := by
    dsimp [leftBase, gap]
    omega
  have hleftPositive : 1 < leftBase := by
    have hnthTwo : 2 ≤ Nat.nth Nat.Prime K := by
      have := hnthPrime.one_lt
      omega
    dsimp [leftBase, gap]
    omega
  have hxK : Nat.nth Nat.Prime K ≤ x := by
    omega
  have hxPositive : 1 < x := by
    have hnthTwo : 2 ≤ Nat.nth Nat.Prime K := by
      have := hnthPrime.one_lt
      omega
    omega
  obtain ⟨west, hwestGt, hwestLe, hwestComp, hwestAvoid, hwestSafe⟩ :=
    vaughan_safe_segment_of_prime_state (Q := Q) (K := K)
      (xLower := leftBase) (bandLower := bandLower) (J := J) (B := B)
      hcard hprime hgap hleftK hleftPositive hbandLower hstate
  obtain ⟨east, heastGt, heastLe, heastComp, heastAvoid, heastSafe⟩ :=
    vaughan_safe_segment_of_prime_state (Q := Q) (K := K)
      (xLower := x) (bandLower := bandLower) (J := J) (B := B)
      hcard hprime hgap hxK hxPositive hbandLower hstate
  have hwest : west < x := by
    dsimp [leftBase, gap] at hwestLe
    omega
  have hwestNear : x ≤ west + D := by
    dsimp [leftBase, gap] at hwestGt hD
    omega
  have heastNear : east ≤ x + D := by
    omega
  have safeWest : ∀ y,
      CorridorBandPoint bandLower B {x := west, y := y} →
        SafePoint {x := west, y := y} := by
    intro y hy
    rcases hy with ⟨hyLower, hyUpper⟩
    change bandLower ≤ y at hyLower
    change y < bandLower + B at hyUpper
    have hi : y - bandLower < B := by omega
    have hyEq : bandLower + (y - bandLower) = y := by omega
    simpa [hyEq] using hwestSafe (y - bandLower) hi
  have safeEast : ∀ y,
      CorridorBandPoint bandLower B {x := east, y := y} →
        SafePoint {x := east, y := y} := by
    intro y hy
    rcases hy with ⟨hyLower, hyUpper⟩
    change bandLower ≤ y at hyLower
    change y < bandLower + B at hyUpper
    have hi : y - bandLower < B := by omega
    have hyEq : bandLower + (y - bandLower) = y := by omega
    simpa [hyEq] using heastSafe (y - bandLower) hi
  exact ⟨west, east, hwest, heastGt, hwest.trans heastGt,
    hwestNear, heastNear, safeWest, safeEast⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorSupportScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

def bandPrimeStateRank (N : ℝ) : ℕ :=
  Nat.ceil (bandPrimeStateConstant * ell N ^ 3)

/-- The precise support distance is eventually absorbed by the paper's
`D_N = ceil(log(N)^11)` scale for every band prime state at that scale. -/
theorem eventually_vaughan_support_product_le_supportGap :
    ∀ᶠ N : ℝ in atTop, ∀ (R : Finset ℕ),
      R.card ≤ bandPrimeStateRank N → (∀ q ∈ R, q.Prime) →
      Nat.nth Nat.Prime R.card * vaughanPolynomialPrimeStateGap R + 1 ≤
        supportGap N := by
  obtain ⟨C, c, hC, hbound⟩ := exists_vaughan_support_product_cubic_log_bound
  let D1 : ℝ := bandPrimeStateConstant + 2
  let D2 : ℝ := bandPrimeStateConstant + c + 3
  let D3 : ℝ := Real.log D2 + 3
  let Ctotal : ℝ := C * D1 * D2 ^ 2 * D3 ^ 5
  have hD1 : 0 < D1 := by dsimp [D1]; linarith [bandPrimeStateConstant_pos]
  have hD2 : 1 < D2 := by dsimp [D2]; linarith [bandPrimeStateConstant_pos]
  have hD3 : 0 < D3 := by
    dsimp [D3]
    have := Real.log_pos hD2
    linarith
  filter_upwards [eventually_large_domain,
    eventually_C_mul_L_pow_lt_ell Ctotal 5] with N hdom hsmall R hcard hprime
  have hell : 1 ≤ ell N := hdom.2.1
  have hL : 1 ≤ L N := hdom.2.2
  have hellPos : 0 < ell N := zero_lt_one.trans_le hell
  let M := bandPrimeStateRank N
  let S : ℝ := (M + c + 2 : ℕ)
  have hMceil : (M : ℝ) ≤ bandPrimeStateConstant * ell N ^ 3 + 1 := by
    dsimp [M, bandPrimeStateRank]
    exact (Nat.ceil_lt_add_one
      (mul_nonneg bandPrimeStateConstant_pos.le (pow_nonneg hellPos.le 3))).le
  have hellCube : (1 : ℝ) ≤ ell N ^ 3 := one_le_pow₀ hell
  have hM1 : ((M + 1 : ℕ) : ℝ) ≤ D1 * ell N ^ 3 := by
    dsimp [D1]
    push_cast
    nlinarith
  have hS : S ≤ D2 * ell N ^ 3 := by
    dsimp [S, D2]
    push_cast
    nlinarith
  have hSgeOne : (1 : ℝ) ≤ S := by
    dsimp [S]
    exact_mod_cast (show 1 ≤ M + c + 2 by omega)
  have hSPos : 0 < S := zero_lt_one.trans_le hSgeOne
  have hlogSNonneg : 0 ≤ Real.log S := Real.log_nonneg hSgeOne
  have hlogS : Real.log S ≤ D3 * L N := by
    have hrightPos : 0 < D2 * ell N ^ 3 := by positivity
    have hmono := Real.log_le_log hSPos hS
    have hlogProduct : Real.log (D2 * ell N ^ 3) =
        Real.log D2 + 3 * L N := by
      rw [Real.log_mul (by positivity : D2 ≠ 0) (pow_ne_zero 3 hellPos.ne'),
        Real.log_pow]
      rw [show Real.log (ell N) = L N by rfl]
      norm_num
    rw [hlogProduct] at hmono
    dsimp [D3]
    have hlogD2 : 0 ≤ Real.log D2 := (Real.log_pos hD2).le
    nlinarith
  have hraw := hbound M R hcard hprime
  have hmajor : C * (M + 1 : ℕ) * S ^ 2 * Real.log S ^ 5 ≤
      Ctotal * ell N ^ 9 * L N ^ 5 := by
    have hS2 := pow_le_pow_left₀ hSPos.le hS 2
    have hlog5 := pow_le_pow_left₀ hlogSNonneg hlogS 5
    have hnonneg1 : 0 ≤ ((M + 1 : ℕ) : ℝ) := by positivity
    have hnonnegS : 0 ≤ S ^ 2 := sq_nonneg S
    have hstep := mul_le_mul
      (mul_le_mul (mul_le_mul le_rfl hM1 (by positivity) hC.le)
        hS2 hnonnegS (by positivity))
      hlog5 (pow_nonneg hlogSNonneg 5) (by positivity)
    dsimp [Ctotal]
    calc
      _ ≤ (C * (D1 * ell N ^ 3) * (D2 * ell N ^ 3) ^ 2) *
          (D3 * L N) ^ 5 := by simpa only [mul_assoc] using hstep
      _ = _ := by ring
  have hten : ell N ^ 10 ≤ ell N ^ 11 := by
    have := pow_le_pow_right₀ hell (by norm_num : 10 ≤ 11)
    exact this
  have hstrict : Ctotal * ell N ^ 9 * L N ^ 5 < ell N ^ 10 := by
    have hscaled := mul_lt_mul_of_pos_right hsmall (pow_pos hellPos 9)
    convert hscaled using 1 <;> ring
  have hceil : ell N ^ 11 ≤ (supportGap N : ℝ) := by
    unfold supportGap
    exact Nat.le_ceil _
  have hfinalReal :
      ((Nat.nth Nat.Prime R.card * vaughanPolynomialPrimeStateGap R + 1 : ℕ) : ℝ) <
        (supportGap N : ℝ) :=
    (((hraw.trans hmajor).trans_lt hstrict).trans_le hten).trans_le hceil
  exact_mod_cast hfinalReal.le

theorem eventually_two_supportGap_add_two_le_half :
    ∀ᶠ N : ℝ in atTop,
      2 * supportGap N + 2 ≤ Nat.floor (N / 2) := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_ell_pow_lt_N 20 11] with N hdom hsmall
  have hell : 1 ≤ ell N := hdom.2.1
  have hgapUpper : (supportGap N : ℝ) ≤ ell N ^ 11 + 1 := by
    unfold supportGap
    exact (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hell) 11)).le
  have hp : (1 : ℝ) ≤ ell N ^ 11 := one_le_pow₀ hell
  have hreal : ((2 * supportGap N + 2 : ℕ) : ℝ) ≤ N / 2 := by
    push_cast
    nlinarith
  exact Nat.le_floor hreal

/-- Scale-specialized version of the paper's support lemma for the actual
prime-factor state of a band in `[N/2,4N]`. -/
theorem eventually_actual_band_safe_supports :
    ∀ᶠ N : ℝ in atTop, ∀ (lower x : ℕ),
      1 < lower → lower + band N - 1 ≤ Nat.floor (4 * N) →
      Nat.floor (N / 2) ≤ x →
      ∃ west east : ℕ,
        west < x ∧ x < east ∧ west < east ∧
        x ≤ west + supportGap N ∧ east ≤ x + supportGap N ∧
        (∀ y, CorridorBandPoint lower (band N) {x := west, y := y} →
          SafePoint {x := west, y := y}) ∧
        (∀ y, CorridorBandPoint lower (band N) {x := east, y := y} →
          SafePoint {x := east, y := y}) := by
  filter_upwards [eventually_bandPrimeState_card_le,
    eventually_vaughan_support_product_le_supportGap,
    eventually_two_supportGap_add_two_le_half] with N hcardScale hgapScale hsmall
  intro lower x hlower hupper hx
  let Q := corridorBandPrimeFactors lower (band N)
  let J := vaughanPolynomialPrimeStateGap Q
  have hQprime : ∀ q ∈ Q, q.Prime := by
    intro q hq
    exact prime_of_mem_corridorBandPrimeFactors hq
  have hQcard : Q.card ≤ bandPrimeStateRank N := hcardScale lower hlower hupper
  have hJgap : PrimeStateCoprimeGapBound Q J :=
    vaughanPolynomial_primeStateCoprimeGapBound Q hQprime
  have hprod : Nat.nth Nat.Prime Q.card * J + 1 ≤ supportGap N :=
    hgapScale Q hQcard hQprime
  have hJpos : 0 < J := hJgap.1
  have hnthLeProd : Nat.nth Nat.Prime Q.card ≤
      Nat.nth Nat.Prime Q.card * J := by
    nlinarith
  have hleft : Nat.nth Nat.Prime Q.card +
      Nat.nth Nat.Prime Q.card * J + 2 ≤ x := by
    have hxSmall := hsmall.trans hx
    omega
  exact exists_vaughan_safe_support_columns hlower le_rfl hJgap hleft hprod

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorLocalizedWitness -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-!
The row-by-row part of Lemma 4.2. It extracts actual vertices of a bad star
walk on selected rough composite rows, and then chooses the actual common
prime divisor at each vertex. No monotone walk or artificial row is inserted.
-/

theorem exists_large_common_prime_of_bad_composite_row
    {z : ℝ} {x y : Nat} (hx : 1 < x) (hy : 1 < y)
    (hrowComposite : Composite y) (hrough : CorridorRough z y)
    (hbad : CorridorBad {x := x, y := y}) :
    ∃ q : Nat, q.Prime ∧ z < (q : ℝ) ∧ q ∣ x ∧ q ∣ y := by
  have hnotVisible : ¬ Visible {x := x, y := y} := by
    intro hvis
    apply hbad
    exact ⟨hx, hy, hvis, Or.inr hrowComposite⟩
  rw [Visible] at hnotVisible
  obtain ⟨q, hq, hqx, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnotVisible
  exact ⟨q, hq, hrough q hq hqy, hqx, hqy⟩

theorem corridor_bad_walk_selected_rows
    {ι : Type*} {z : ℝ} {lower B : Nat}
    (row : ι → Nat) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hcrossBelow : ∀ i, start.y < row i)
    (hcrossAbove : ∀ i, row i ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ point : ι → LatticePoint, ∃ q : ι → Nat,
      (∀ i, point i ∈ walk.support) ∧
      (∀ i, (point i).y = row i) ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, z < (q i : ℝ)) ∧
      (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
      Function.Injective q := by
  classical
  choose index hindex hrowhit using fun i =>
    starWalk_hits_y_of_crosses_above walk (hcrossBelow i) (hcrossAbove i)
  choose q hqprime hqrough hqx hqy using fun i =>
    let hhit := hrowhit i
    have hcomp : Composite (walk.getVert (index i)).y := by
      simpa [hhit] using hrowComposite i
    have hroughPoint : CorridorRough z (walk.getVert (index i)).y := by
      simpa [hhit] using hrough i
    exists_large_common_prime_of_bad_composite_row
      (hcoordinate _ (walk.getVert_mem_support (index i))).1
      (hcoordinate _ (walk.getVert_mem_support (index i))).2
      hcomp hroughPoint
      (hbad _ (walk.getVert_mem_support (index i)))
  let point : ι → LatticePoint := fun i => walk.getVert (index i)
  have hpointmem : ∀ i, point i ∈ walk.support := by
    intro i
    exact walk.getVert_mem_support (index i)
  have hpointrow : ∀ i, (point i).y = row i := by
    intro i
    exact hrowhit i
  have hqinjective : Function.Injective q := by
    exact corridorRough_selected_primes_injective row q hrow hrough hband hB
      hqprime (fun i => by simpa only [point, hrowhit i] using hqy i)
  refine ⟨point, q, hpointmem, hpointrow, hqprime, hqrough, ?_, hqinjective⟩
  intro i
  exact ⟨hqx i, hqy i⟩

/-- Closed-band endpoint version of `corridor_bad_walk_selected_rows`.
Selected rows are allowed to equal the first row of the chronological
subcrossing, as in the paper's literal closed block. -/
theorem corridor_bad_walk_selected_rows_closed
    {ι : Type*} {z : ℝ} {lower B : Nat}
    (row : ι → Nat) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hband : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hB : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    {start finish : LatticePoint} (walk : starLatticeGraph.Walk start finish)
    (hcrossBelow : ∀ i, start.y ≤ row i)
    (hcrossAbove : ∀ i, row i ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ point : ι → LatticePoint, ∃ q : ι → Nat,
      (∀ i, point i ∈ walk.support) ∧
      (∀ i, (point i).y = row i) ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, z < (q i : ℝ)) ∧
      (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
      Function.Injective q := by
  classical
  have hexistsIndex : ∀ i, ∃ index ≤ walk.length,
      (walk.getVert index).y = row i := by
    intro i
    rcases eq_or_lt_of_le (hcrossBelow i) with heq | hlt
    · exact ⟨0, Nat.zero_le _, by simpa [heq]⟩
    · exact starWalk_hits_y_of_crosses_above walk hlt (hcrossAbove i)
  choose index hindex hrowhit using hexistsIndex
  choose q hqprime hqrough hqx hqy using fun i =>
    let hhit := hrowhit i
    have hcomp : Composite (walk.getVert (index i)).y := by
      simpa [hhit] using hrowComposite i
    have hroughPoint : CorridorRough z (walk.getVert (index i)).y := by
      simpa [hhit] using hrough i
    exists_large_common_prime_of_bad_composite_row
      (hcoordinate _ (walk.getVert_mem_support (index i))).1
      (hcoordinate _ (walk.getVert_mem_support (index i))).2
      hcomp hroughPoint
      (hbad _ (walk.getVert_mem_support (index i)))
  let point : ι → LatticePoint := fun i => walk.getVert (index i)
  have hpointmem : ∀ i, point i ∈ walk.support := by
    intro i
    exact walk.getVert_mem_support (index i)
  have hpointrow : ∀ i, (point i).y = row i := by
    intro i
    exact hrowhit i
  have hqinjective : Function.Injective q := by
    exact corridorRough_selected_primes_injective row q hrow hrough hband hB
      hqprime (fun i => by simpa only [point, hrowhit i] using hqy i)
  refine ⟨point, q, hpointmem, hpointrow, hqprime, hqrough, ?_, hqinjective⟩
  intro i
  exact ⟨hqx i, hqy i⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorWalkInterval -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-! Literal finite subwalks between two chronological indices.  This is the
path object required by the first/last band-hit paragraph of Lemma 4.2; it
does not replace that paragraph by an arbitrary walk with matching endpoints. -/

def corridorWalkInterval
    {V : Type*} {G : SimpleGraph V} {start finish : V}
    (walk : G.Walk start finish) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (walk.getVert i) (walk.getVert j) :=
  ((walk.drop i).take (j - i)).copy rfl (by
    rw [SimpleGraph.Walk.drop_getVert]
    congr
    omega)

theorem corridorWalkInterval_isSubwalk
    {V : Type*} {G : SimpleGraph V} {start finish : V}
    (walk : G.Walk start finish) (i j : ℕ) (hij : i ≤ j) :
    (corridorWalkInterval walk i j hij).IsSubwalk walk := by
  have htake : ((walk.drop i).take (j - i)).IsSubwalk (walk.drop i) :=
    SimpleGraph.Walk.isSubwalk_take _ _
  have hdrop : (walk.drop i).IsSubwalk walk :=
    SimpleGraph.Walk.isSubwalk_drop _ _
  have hsub := htake.trans hdrop
  unfold corridorWalkInterval
  exact hsub.copy rfl (by
    rw [SimpleGraph.Walk.drop_getVert]
    congr
    omega) rfl rfl

theorem corridorWalkInterval_support_subset
    {V : Type*} {G : SimpleGraph V} {start finish : V}
    (walk : G.Walk start finish) (i j : ℕ) (hij : i ≤ j) :
    (corridorWalkInterval walk i j hij).support ⊆ walk.support :=
  (corridorWalkInterval_isSubwalk walk i j hij).support_subset

theorem corridor_bad_walk_interval
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {i j lower B : ℕ} (hij : i ≤ j)
    (hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k))
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ subwalk : starLatticeGraph.Walk (walk.getVert i) (walk.getVert j),
      (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
      (∀ p, p ∈ subwalk.support → 1 < p.x ∧ 1 < p.y) ∧
      (∀ p, p ∈ subwalk.support → CorridorBad p) := by
  let subwalk := corridorWalkInterval walk i j hij
  refine ⟨subwalk, ?_, ?_, ?_⟩
  · intro p hp
    have hpOriginal : p ∈ walk.support :=
      corridorWalkInterval_support_subset walk i j hij hp
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hklen : k ≤ subwalk.length := by
      have hklt : k < subwalk.support.length := hk
      simpa [SimpleGraph.Walk.length_support] using hklt
    have hki : i ≤ i + k := Nat.le_add_right _ _
    have hkj : i + k ≤ j := by
      dsimp [subwalk, corridorWalkInterval] at hklen
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length] at hklen
      omega
    have hsubGet : subwalk.getVert k = p := by
      rw [subwalk.getVert_eq_support_getElem hklen]
      exact hpk
    have hintervalGet : subwalk.getVert k = walk.getVert (i + k) := by
      dsimp [subwalk, corridorWalkInterval]
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        SimpleGraph.Walk.drop_getVert]
      congr
      omega
    have hget : p = walk.getVert (i + k) := hsubGet.symm.trans hintervalGet
    rw [hget]
    exact hband (i + k) hki hkj
  · intro p hp
    exact hcoordinate p (corridorWalkInterval_support_subset walk i j hij hp)
  · intro p hp
    exact hbad p (corridorWalkInterval_support_subset walk i j hij hp)

/-- The paper's chronological band restriction: take the first visit to the
upper row and the last preceding visit to the lower row.  The returned walk
is an actual subwalk of the supplied bad crossing and every one of its
vertices stays in the closed band. -/
theorem exists_corridor_bad_band_subwalk
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {lower B : ℕ} (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : starLatticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
        (∀ p, p ∈ subwalk.support → 1 < p.x ∧ 1 < p.y) ∧
        (∀ p, p ∈ subwalk.support → CorridorBad p) := by
  let upper := lower + B - 1
  have hlowerUpper : lower < upper := by
    dsimp [upper]
    omega
  have hexistsUpper :
      ∃ k, k ≤ walk.length ∧ upper ≤ (walk.getVert k).y := by
    refine ⟨walk.length, Nat.le_refl _, ?_⟩
    simpa [upper] using hfinishAbove
  let j := Nat.find hexistsUpper
  have hj := Nat.find_spec hexistsUpper
  have hjpos : 0 < j := by
    by_contra hnot
    have hjzero : j = 0 := by omega
    have huStart : upper ≤ start.y := by
      simpa [j, hjzero] using hj.2
    omega
  have hbeforeUpper : ∀ k, k < j → (walk.getVert k).y < upper := by
    intro k hkj
    have hklen : k ≤ walk.length := le_trans (Nat.le_of_lt hkj) hj.1
    have hnot := Nat.find_min hexistsUpper hkj
    push Not at hnot
    exact hnot hklen
  have hadjUpper :
      StarAdjacent (walk.getVert (j - 1)) (walk.getVert j) := by
    have hindex : j - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : j - 1 + 1 = j := by omega
    simpa [hsucc] using! hstep
  have hjUpper : (walk.getVert j).y = upper := by
    have hprev := hbeforeUpper (j - 1) (by omega)
    have hstep := starAdjacent_y_le_succ hadjUpper
    have hjge : upper ≤ (walk.getVert j).y := by
      simpa [j] using hj.2
    omega
  let lowerHit : ℕ → Prop := fun k => (walk.getVert k).y ≤ lower
  let i := Nat.findGreatest lowerHit j
  have hzeroLower : lowerHit 0 := by
    dsimp [lowerHit]
    simpa using hstartBelow
  have hiLower : lowerHit i :=
    Nat.findGreatest_spec (P := lowerHit) (Nat.zero_le j) hzeroLower
  have hij : i ≤ j := Nat.findGreatest_le j
  have hiltj : i < j := by
    by_contra hnot
    have hijEq : i = j := by omega
    dsimp [lowerHit] at hiLower
    rw [hijEq, hjUpper] at hiLower
    omega
  have hadjLower :
      StarAdjacent (walk.getVert i) (walk.getVert (i + 1)) := by
    have hindex : i < walk.length := lt_of_lt_of_le hiltj hj.1
    exact walk.adj_getVert_succ hindex
  have hafterLower : lower < (walk.getVert (i + 1)).y := by
    have hnot := Nat.findGreatest_is_greatest (P := lowerHit)
      (show i < i + 1 by omega) (show i + 1 ≤ j by omega)
    dsimp [lowerHit] at hnot
    omega
  have hiEq : (walk.getVert i).y = lower := by
    dsimp [lowerHit] at hiLower
    have hstep := starAdjacent_y_le_succ hadjLower
    omega
  have hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k) := by
    intro k hik hkj
    constructor
    · rcases eq_or_lt_of_le hik with rfl | hiklt
      · exact hiEq.ge
      · have hnot := Nat.findGreatest_is_greatest (P := lowerHit) hiklt hkj
        dsimp [lowerHit] at hnot
        omega
    · rcases eq_or_lt_of_le hkj with rfl | hkjlt
      · rw [hjUpper]
        dsimp [upper]
        omega
      · have hkUpper := hbeforeUpper k hkjlt
        dsimp [upper] at hkUpper
        omega
  obtain ⟨subwalk, hsubBand, hsubCoordinate, hsubBad⟩ :=
    corridor_bad_walk_interval walk hij hband hcoordinate hbad
  exact ⟨walk.getVert i, walk.getVert j, subwalk,
    hiEq, by simpa [upper] using hjUpper, walk.getVert_mem_support i,
    hsubBand, hsubCoordinate, hsubBad⟩

/-- One literal consumer from an original bottom-to-top bad crossing to the
selected rough-row vertices and their distinct large common prime divisors. -/
theorem corridor_bad_crossing_selected_rows
    {ι : Type*} {z : ℝ} {lower B : ℕ}
    (row : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hrowBand : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hBz : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : starLatticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        ∃ point : ι → LatticePoint, ∃ q : ι → ℕ,
          (∀ i, point i ∈ subwalk.support) ∧
          (∀ i, (point i).y = row i) ∧
          (∀ i, (q i).Prime) ∧
          (∀ i, z < (q i : ℝ)) ∧
          (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
          Function.Injective q := by
  obtain ⟨bandStart, bandFinish, subwalk,
      hstartRow, hfinishRow, hstartMem, hsubBand, hsubCoordinate, hsubBad⟩ :=
    exists_corridor_bad_band_subwalk walk hB hstartBelow hfinishAbove
      hcoordinate hbad
  have hcrossBelow : ∀ i, bandStart.y ≤ row i := by
    intro i
    rw [hstartRow]
    exact (hrowBand i).1
  have hcrossAbove : ∀ i, row i ≤ bandFinish.y := by
    intro i
    rw [hfinishRow]
    have hiUpper := (hrowBand i).2
    omega
  obtain ⟨point, q, hpointMem, hpointRow, hqPrime, hqLarge, hqDiv, hqInj⟩ :=
    corridor_bad_walk_selected_rows_closed row hrow hrough hrowBand hBz
      hrowComposite subwalk hcrossBelow hcrossAbove hsubCoordinate hsubBad
  exact ⟨bandStart, bandFinish, subwalk, hstartRow, hfinishRow, hstartMem,
    point, q, hpointMem, hpointRow, hqPrime, hqLarge, hqDiv, hqInj⟩

/-- Full finite localization consumer of Lemma 4.2, once the paper's support
columns and selected rough rows have been produced.  The base is the actual
first vertex of the chronological band subcrossing. -/
theorem corridor_bad_crossing_localized_rows
    {ι : Type*} {z : ℝ} {lower B D xLower : ℕ}
    (row : ι → ℕ) (hrow : Function.Injective row)
    (hrough : ∀ i, CorridorRough z (row i))
    (hrowBand : ∀ i, lower ≤ row i ∧ row i < lower + B)
    (hBz : (B : ℝ) < z)
    (hrowComposite : ∀ i, Composite (row i))
    (hsupports : ∀ x : ℕ, xLower ≤ x → ∃ west east : ℕ,
      west < x ∧ x < east ∧ west < east ∧
      x ≤ west + D ∧ east ≤ x + D ∧
      (∀ y, CorridorBandPoint lower B {x := west, y := y} →
        SafePoint {x := west, y := y}) ∧
      (∀ y, CorridorBandPoint lower B {x := east, y := y} →
        SafePoint {x := east, y := y}))
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y)
    (hcoordinate : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y)
    (hwalkXLower : ∀ p, p ∈ walk.support → xLower ≤ p.x)
    (hbad : ∀ p, p ∈ walk.support → CorridorBad p) :
    ∃ base : LatticePoint, ∃ point : ι → LatticePoint, ∃ q : ι → ℕ,
      base ∈ walk.support ∧
      (∀ i, Nat.dist (point i).x base.x ≤ 2 * D ∧
        Nat.dist (point i).y base.y ≤ B) ∧
      (∀ i, (point i).y = row i) ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, z < (q i : ℝ)) ∧
      (∀ i, (q i) ∣ (point i).x ∧ (q i) ∣ (point i).y) ∧
      Function.Injective q := by
  obtain ⟨base, bandFinish, subwalk,
      hbaseRow, hfinishRow, hbaseMem, hsubBand, hsubCoordinate, hsubBad⟩ :=
    exists_corridor_bad_band_subwalk walk hB hstartBelow hfinishAbove
      hcoordinate hbad
  obtain ⟨west, east, hwest, heast, hwestEast,
      hwestNear, heastNear, safeWest, safeEast⟩ :=
    hsupports base.x (hwalkXLower base hbaseMem)
  have hcrossBelow : ∀ i, base.y ≤ row i := by
    intro i
    rw [hbaseRow]
    exact (hrowBand i).1
  have hcrossAbove : ∀ i, row i ≤ bandFinish.y := by
    intro i
    rw [hfinishRow]
    have hiUpper := (hrowBand i).2
    omega
  obtain ⟨point, q, hpointMem, hpointRow, hqPrime, hqLarge, hqDiv, hqInj⟩ :=
    corridor_bad_walk_selected_rows_closed row hrow hrough hrowBand hBz
      hrowComposite subwalk hcrossBelow hcrossAbove hsubCoordinate hsubBad
  have hspan : ∀ i, Nat.dist (point i).x base.x ≤ 2 * D ∧
      Nat.dist (point i).y base.y ≤ B := by
    intro i
    exact corridor_bad_walk_support_span safeWest safeEast subwalk hwest
      heast hwestEast hsubBand hsubBad hwestNear heastNear (hpointMem i)
  exact ⟨base, point, q, hbaseMem, hspan, hpointRow,
    hqPrime, hqLarge, hqDiv, hqInj⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorScaleLogBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

/-- The literal rounded radius 2 ceil(ell^11) + ceil(10000 ell^2). -/
theorem radius_bounds {N : ℝ} (hell : 1 ≤ ell N) :
    1 ≤ radius N ∧ (radius N : ℝ) ≤ 10005 * ell N ^ 11 := by
  have hell0 : 0 ≤ ell N := zero_le_one.trans hell
  have hp1 : (1 : ℝ) ≤ ell N ^ 11 := one_le_pow₀ hell
  have hp2 : ell N ^ 2 ≤ ell N ^ 11 := pow_le_pow_right₀ hell (by norm_num)
  have hD : (supportGap N : ℝ) ≤ ell N ^ 11 + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg hell0 11)).le
  have hB : (band N : ℝ) ≤ 10000 * ell N ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (sq_nonneg (ell N)))).le
  have hD1Real : (1 : ℝ) ≤ supportGap N := hp1.trans (Nat.le_ceil _)
  have hD1 : 1 ≤ supportGap N := by exact_mod_cast hD1Real
  constructor
  · unfold radius
    omega
  · simp only [radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith

theorem radius_pos {N : ℝ} (hell : 1 ≤ ell N) : 0 < (radius N : ℝ) := by
  exact_mod_cast (show 0 < radius N from (radius_bounds hell).1)

theorem log_radius_le {N : ℝ} (hell : 1 ≤ ell N) (hL : 1 ≤ L N) :
    Real.log (radius N : ℝ) ≤ 10015 * L N := by
  have he0 : 0 < ell N := zero_lt_one.trans_le hell
  have hbound := Real.log_le_log (radius_pos hell) (radius_bounds hell).2
  rw [Real.log_mul (by norm_num : (10005 : ℝ) ≠ 0) (pow_ne_zero _ he0.ne'), Real.log_pow] at hbound
  norm_num only [Nat.cast_ofNat] at hbound
  have hconst := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10005)
  change Real.log (radius N : ℝ) ≤ 10015 * Real.log (ell N)
  change 1 ≤ Real.log (ell N) at hL
  linarith

theorem log_rows_le {N : ℝ} (hL : 1 ≤ L N) :
    Real.log (rows N : ℝ) ≤ 20000002 * L N := by
  obtain ⟨hr, hrUpper⟩ := rows_bounds hL
  have hr0 : (0 : ℝ) < rows N := by exact_mod_cast (show 0 < rows N from hr)
  have hL0 : 0 < L N := zero_lt_one.trans_le hL
  have hb := Real.log_le_log hr0 hrUpper
  rw [Real.log_mul (by norm_num : (20000000 : ℝ) ≠ 0) (pow_ne_zero _ hL0.ne'), Real.log_pow] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20000000)
  have hlogL := Real.log_le_sub_one_of_pos hL0
  linarith

theorem coefficientBound_pos {N : ℝ} (hell : 1 ≤ ell N) : 0 < coefficientBound N := by
  exact mul_pos (by exact_mod_cast Nat.factorial_pos (rows N))
    (pow_pos (radius_pos hell) _)

/-- An explicit witness for the paper's O(L^4) coefficient-log estimate. -/
theorem log_coefficientBound_le {N : ℝ} (hell : 1 ≤ ell N) (hL : 1 ≤ L N) :
    Real.log (coefficientBound N) ≤ 2000000000000000 * L N ^ 4 := by
  obtain ⟨hr, hrUpper⟩ := rows_bounds hL
  have hdUpper := (degree_bounds hL).2
  have hr0 : (0 : ℝ) ≤ rows N := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hL0 : 0 ≤ L N := zero_le_one.trans hL
  have hfact := Erdos696.Mertens.log_factorial_le (rows N) hr
  have hrowlog : (rows N : ℝ) * Real.log (rows N : ℝ) ≤
      (20000000 * L N ^ 2) * (20000002 * L N) := by
    exact (mul_le_mul_of_nonneg_left (log_rows_le hL) hr0).trans
      (mul_le_mul_of_nonneg_right hrUpper (mul_nonneg (by norm_num) hL0))
  have hdr : (degree N : ℝ) * (rows N : ℝ) ≤ (5000 * L N) * (20000000 * L N ^ 2) :=
    mul_le_mul hdUpper hrUpper hr0 (mul_nonneg (by norm_num) hL0)
  have hradiuslog : (degree N : ℝ) * (rows N : ℝ) * Real.log (radius N : ℝ) ≤
      ((5000 * L N) * (20000000 * L N ^ 2)) * (10015 * L N) := by
    exact (mul_le_mul_of_nonneg_left (log_radius_le hell hL) (mul_nonneg hd0 hr0)).trans
      (mul_le_mul_of_nonneg_right hdr (mul_nonneg (by norm_num) hL0))
  have hL34 : L N ^ 3 ≤ L N ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  rw [coefficientBound,
    Real.log_mul (by exact_mod_cast (Nat.factorial_ne_zero (rows N)))
      (pow_ne_zero _ (radius_pos hell).ne'), Real.log_pow, Nat.cast_mul]
  calc
    Real.log ((rows N).factorial : ℝ) + (degree N : ℝ) * (rows N : ℝ) * Real.log (radius N : ℝ) ≤
        (20000000 * L N ^ 2) * (20000002 * L N) +
          ((5000 * L N) * (20000000 * L N ^ 2)) * (10015 * L N) :=
      add_le_add (hfact.trans hrowlog) hradiuslog
    _ ≤ 2000000000000000 * L N ^ 4 := by
      nlinarith [pow_nonneg hL0 4]

theorem valueBound_pos {N : ℝ} (hN : 0 < N) (hell : 1 ≤ ell N) : 0 < valueBound N := by
  unfold valueBound
  exact mul_pos (mul_pos (by positivity) (coefficientBound_pos hell))
    (pow_pos (mul_pos (by norm_num) hN) _)

/-- An explicit O(L^4) remainder after the leading d log N term. -/
theorem log_valueBound_le {N : ℝ} (hN : 0 < N) (hell : 1 ≤ ell N) (hL : 1 ≤ L N) :
    Real.log (valueBound N) ≤ (degree N : ℝ) * ell N + 3000000000000000 * L N ^ 4 := by
  have hr0 : (0 : ℝ) ≤ rows N := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hr1 : (0 : ℝ) < (rows N : ℝ) + 1 := by positivity
  have hc := coefficientBound_pos hell
  have hcoef := log_coefficientBound_le hell hL
  have hrows := (rows_bounds hL).2
  have hdegree := (degree_bounds hL).2
  have hcard := Real.log_le_sub_one_of_pos hr1
  have hlog4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hdlog : (degree N : ℝ) * Real.log 4 ≤ 15000 * L N := by
    have ht := mul_le_mul_of_nonneg_left hlog4 hd0
    nlinarith
  have hL24 : L N ^ 2 ≤ L N ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hL14 : L N ≤ L N ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (by norm_num : 1 ≤ 4))
  rw [valueBound, Real.log_mul (mul_ne_zero hr1.ne' hc.ne')
    (pow_ne_zero _ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hN.ne')),
    Real.log_mul hr1.ne' hc.ne', Real.log_pow,
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hN.ne']
  change _ ≤ (degree N : ℝ) * Real.log N + 3000000000000000 * L N ^ 4
  nlinarith [pow_nonneg (zero_le_one.trans hL) 4]

end

end Erdos1212Kernel.CorridorScale
end
