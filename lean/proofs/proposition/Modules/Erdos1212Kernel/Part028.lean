import Erdos1212Kernel.Part006
import Erdos1212Kernel.Part007
import Erdos1212Kernel.Part011
import Erdos1212Kernel.Part023
import Erdos1212Kernel.Part024
import Erdos1212Kernel.Part025
import Erdos1212Kernel.Part026
import Erdos1212Kernel.Part027
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- Erdos1212Kernel.IwaniecPaperAChildDomain -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperChild_level_gt_one {level : Real} (hy : 1 < level) {p : Nat}
    (hp : p.Prime) (ht : 2 ≤ Real.log level / Real.log (p : Real)) :
    1 < level / (p : Real) := by
  have hp0 : (0 : Real) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hlogp := Real.log_pos hp1
  have hprod := (le_div_iff₀ hlogp).mp ht
  have hlog : Real.log (p : Real) < Real.log level := by linarith only [hprod, hlogp]
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hp0, Real.exp_log (show 0 < level by linarith)] at hexp
  exact (one_lt_div hp0).mpr hexp

theorem iwaniecPaperChild_xi_of_parent_parameter {level : Real} (hy : 1 < level) {p : Nat}
    (hp : p.Prime) (ht : 2 ≤ Real.log level / Real.log (p : Real))
    (htxi : Real.log level / Real.log (p : Real) ≤ iwaniecPaperXi level) :
    Real.log (level / (p : Real)) / Real.log (p : Real) ≤ iwaniecPaperXi (level / (p : Real)) := by
  have hchild := iwaniecPaperChild_level_gt_one hy hp ht
  have hp1 : (1 : Real) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpLog : 0 < Real.log (p : Real) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hL : 0 < Real.log level := Real.log_pos hy
  have hLc : 0 < Real.log (level / (p : Real)) := Real.log_pos hchild
  have hulevel : 0 < Real.log (Real.log (3 * level)) :=
    (by norm_num : (0 : Real) < 1 / 16).trans (iwaniecShiftedLogLog_gt_sixteenth hy)
  have huchild : 0 < Real.log (Real.log (3 * (level / (p : Real)))) :=
    (by norm_num : (0 : Real) < 1 / 16).trans (iwaniecShiftedLogLog_gt_sixteenth hchild)
  have hchildLe : level / (p : Real) ≤ level := div_le_self (by linarith) hp1
  have hlog3 := Real.log_le_log (show 0 < 3 * (level / (p : Real)) by linarith)
    (show 3 * (level / (p : Real)) ≤ 3 * level by linarith)
  have hloglog := Real.log_le_log (Real.log_pos (show 1 < 3 * (level / (p : Real)) by linarith)) hlog3
  have hden := Real.rpow_le_rpow huchild.le hloglog (by norm_num : (0 : Real) ≤ 11 / 5)
  have hraw := (div_le_div_iff₀ hpLog (Real.rpow_pos_of_pos hulevel (11 / 5 : Real))).mp htxi
  have hparent : Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) ≤ Real.log (p : Real) := by
    exact (mul_le_mul_iff_right₀ hL).mp hraw
  unfold iwaniecPaperXi
  exact div_le_div_of_nonneg_left hLc.le (Real.rpow_pos_of_pos huchild (11 / 5 : Real)) (hden.trans hparent)

theorem iwaniecPaperBand_child_domain (rank : Nat) {level s : Real}
    (hy : 1 < level) (hξ : iwaniecAuxSZero ≤ iwaniecPaperXi level)
    (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) {p : Nat}
    (hp : p ∈ iwaniecStrictPrimeBand
      (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s))) :
    1 < level / (p : Real) ∧
      iwaniecAuxGStart rank ≤ Real.log (level / (p : Real)) / Real.log (p : Real) ∧
      Real.log (level / (p : Real)) / Real.log (p : Real) ≤ iwaniecPaperXi (level / (p : Real)) := by
  obtain ⟨hpPool, hpLower⟩ := Finset.mem_filter.mp hp
  have hprime := (mem_iwaniecStrictPrimePool.mp hpPool).1
  have hpLog := Real.log_pos (show (1 : Real) < p by exact_mod_cast hprime.one_lt)
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have ht := iwaniecPaperBand_child_parameter_lower hy (show 0 < s by linarith) hp
  have ht2 : 2 ≤ Real.log level / Real.log (p : Real) := hs2.trans ht
  have hξsub : 0 < iwaniecPaperXi level - 1 := by linarith [iwaniecAuxSZero_large]
  have hlogLower := Real.log_le_log (Real.exp_pos (Real.log level / (iwaniecPaperXi level - 1))) hpLower
  rw [Real.log_exp] at hlogLower
  have hprod := (div_le_iff₀ hξsub).mp hlogLower
  have htξ : Real.log level / Real.log (p : Real) ≤ iwaniecPaperXi level := by
    have hh : Real.log level / Real.log (p : Real) ≤ iwaniecPaperXi level - 1 :=
      (div_le_iff₀ hpLog).mpr (by linarith only [hprod])
    linarith only [hh]
  refine ⟨iwaniecPaperChild_level_gt_one hy hprime ht2, ?_,
    iwaniecPaperChild_xi_of_parent_parameter hy hprime ht2 htξ⟩
  rw [iwaniecPaperChild_logParameter (show 0 < level by linarith) hprime]
  unfold iwaniecCorollaryThreeDomainStart at hs
  linarith only [hs, ht]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQChildMajorant -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecPaperQChildMainTerm (rank : Nat) (level : Real) (p : Nat) : Real :=
  iwaniecParitySieveProfile rank (Real.log (level / (p : Real)) / Real.log (p : Real)) /
    Real.log (level / (p : Real)) / (p : Real)

def iwaniecPaperQChildErrorTerm (rank : Nat) (level : Real) (p : Nat) : Real :=
  (iwaniecAuxWeightPower (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real)) *
    iwaniecAuxG rank (Real.log (level / (p : Real)) / Real.log (p : Real)) /
      Real.log (level / (p : Real)) ^ 2) / (p : Real)

/-- Exact child normalization for Q. There is no support count, y factor,
or replacement of the reciprocal-prime weight in this inequality. -/
theorem iwaniecPaperQChild_error_le_source (rank : Nat) {level : Real}
    (hy : 1 < level) {p : Nat} (hp : p.Prime)
    (ht : iwaniecCorollaryThreeDomainStart rank ≤ Real.log level / Real.log (p : Real)) :
    iwaniecPaperQChildErrorTerm rank level p ≤
      iwaniecCorollaryThreePrimeWeight rank level p / (p : Real) := by
  unfold iwaniecPaperQChildErrorTerm
  rw [iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hp]
  have ht2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans ht
  have hW := iwaniecPaperChild_weight_le_source_base hy hp ht2
  have harg : iwaniecAuxGStart rank ≤ Real.log level / Real.log (p : Real) - 1 := by
    unfold iwaniecCorollaryThreeDomainStart at ht
    linarith only [ht]
  have hG := (iwaniecAuxG_pos_exactDomain rank harg).le
  have hh := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hG)
      (sq_nonneg (Real.log (level / (p : Real))))) (Nat.cast_nonneg p : (0 : Real) ≤ p)
  convert hh using 1 <;> unfold iwaniecCorollaryThreePrimeWeight <;> ring

theorem iwaniecPaperQBand_child_error_sum_le (rank : Nat) {level s R : Real}
    (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    (∑ p ∈ iwaniecStrictPrimeBand R (Real.exp (Real.log level / s)),
      iwaniecPaperQChildErrorTerm rank level p) ≤
    ∑ p ∈ iwaniecStrictPrimeBand R (Real.exp (Real.log level / s)),
      iwaniecCorollaryThreePrimeWeight rank level p / (p : Real) := by
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hp).1).1
  exact iwaniecPaperQChild_error_le_source rank hy hprime
    (hs.trans (iwaniecPaperBand_child_parameter_lower hy (by linarith) hp))

theorem exists_iwaniecPaperQBand_child_error_bound :
    ∃ K : Real, 0 < K ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        iwaniecPaperQChildErrorTerm rank level p) ≤
      (iwaniecAuxWeightPower level (max iwaniecAuxSZero s) * iwaniecAuxG (rank + 1) s /
        Real.log level ^ 2) *
        (1 + 100 * K * iwaniecPaperXi level ^ 2 *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level))) := by
  obtain ⟨K, hK, hsource⟩ := exists_iwaniecCorollaryThree_strict_band_constant
  refine ⟨K, hK, ?_⟩
  intro rank level s hy hξ hs hsξ
  exact (iwaniecPaperQBand_child_error_sum_le rank hy hs).trans
    (hsource rank level s hy hξ hs hsξ)

/-- Consume the rank-n Q induction hypothesis on the literal child
levels and xi(child) domains, with main and error masses kept separate. -/
theorem iwaniecPaperQ_child_sum_le (rank : Nat) {C level s : Real}
    (hy : 1 < level) (hξ : iwaniecAuxSZero ≤ iwaniecPaperXi level)
    (hs : iwaniecCorollaryThreeDomainStart rank ≤ s)
    (hIH : ∀ y t : Real, 1 < y → iwaniecAuxGStart rank ≤ t → t ≤ iwaniecPaperXi y →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank y t <
        iwaniecPaperQMajorant C rank y t) :
    Real.exp Real.eulerMascheroniConstant *
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        iwaniecPaperQ rank (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) ≤
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        iwaniecPaperQChildMainTerm rank level p) +
      (C * ((rank : Real) / ((rank : Real) + 1))) *
        ∑ p ∈ iwaniecStrictPrimeBand
          (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
          iwaniecPaperQChildErrorTerm rank level p := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨hchild, hstart, hxi⟩ := iwaniecPaperBand_child_domain rank hy hξ hs hp
  have hh := div_le_div_of_nonneg_right
    (hIH (level / (p : Real)) (Real.log (level / (p : Real)) / Real.log (p : Real))
      hchild hstart hxi).le (Nat.cast_nonneg p : (0 : Real) ≤ p)
  rw [← iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hprime]
  dsimp only [iwaniecPaperQMajorant, iwaniecPaperQChildMainTerm, iwaniecPaperQChildErrorTerm] at hh ⊢
  convert hh using 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQBandRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecStrictPrimePool_real_sum_split (weight : Nat → Real)
    {lower upper : Real} (h : lower ≤ upper) :
    (∑ p ∈ iwaniecStrictPrimePool upper, weight p) =
      (∑ p ∈ iwaniecStrictPrimePool lower, weight p) +
        ∑ p ∈ iwaniecStrictPrimeBand lower upper, weight p := by
  have hsum := Finset.sum_sdiff (f := weight) (iwaniecStrictPrimePool_mono h)
  rw [iwaniecStrictPrimePool_sdiff_eq_band] at hsum
  linarith only [hsum]

theorem iwaniecPaperQ_successor_recursion (n : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart n ≤ s) :
    iwaniecPaperQ (n + 1) level s =
      (∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
        iwaniecPaperQ n (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) +
      if Even (n + 1) then iwaniecPaperD2 level s else 0 := by
  by_cases hn : Even n
  · obtain ⟨k, hk⟩ := hn
    have heq : n = 2 * k := by omega
    clear hk
    subst n
    have he : Even (2 * k) := ⟨k, by omega⟩
    have hs3 : 3 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, he] at hs
      exact hs
    simpa only [Nat.even_add_one, he, not_true_eq_false, if_false, add_zero] using
      iwaniecPaperQ_odd_recursion_unbanded k hy hs3
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
    have heq : n = 2 * k + 1 := by omega
    clear hk
    subst n
    have ho : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, by omega⟩
    have he : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hs2 : 2 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, ho] at hs
      exact hs
    simpa only [Nat.add_assoc, show (1 : Nat) + 1 = 2 by rfl, he, if_true] using
      iwaniecPaperQ_even_recursion_unbanded k hy hs2

/-- Exact band splitting before any support vanishing is applied. Both
endpoint d2 contributions remain explicit. -/
theorem iwaniecPaperQ_band_recursion_with_corrections (n : Nat) {level s T : Real}
    (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart n ≤ s) (hsT : s ≤ T) :
    iwaniecPaperQ (n + 1) level s = iwaniecPaperQ (n + 1) level T +
      (∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / T)) (Real.exp (Real.log level / s)),
        iwaniecPaperQ n (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) +
      (if Even (n + 1) then iwaniecPaperD2 level s else 0) -
      (if Even (n + 1) then iwaniecPaperD2 level T else 0) := by
  have hleft := iwaniecPaperQ_successor_recursion n hy hs
  have hright := iwaniecPaperQ_successor_recursion n hy (hs.trans hsT)
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds n).1.trans hs
  have hsplit := iwaniecStrictPrimePool_real_sum_split
    (fun p => iwaniecPaperQ n (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) / (p : Real))
    (iwaniecPaperCutoff_antitone hy (by linarith) hsT)
  linarith only [hleft, hright, hsplit]

/-- The source's middle-rank band identity. The far d2 term is removed
only after its quartic support has been proved empty. -/
theorem iwaniecPaperQ_successor_band_recursion (n : Nat) {level s T : Real}
    (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart n ≤ s)
    (hsT : s ≤ T) (hT : 4 ≤ T) :
    iwaniecPaperQ (n + 1) level s = iwaniecPaperQ (n + 1) level T +
      (∑ p ∈ iwaniecStrictPrimeBand (Real.exp (Real.log level / T)) (Real.exp (Real.log level / s)),
        iwaniecPaperQ n (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1) / (p : Real)) +
      if Even (n + 1) then iwaniecPaperD2 level s else 0 := by
  rw [iwaniecPaperQ_band_recursion_with_corrections n hy hs hsT,
    iwaniecPaperD2_eq_zero_of_four_le hy hT, ite_self, sub_zero]

/-- The source's extension from the recursion domain to 1<=s<=3 for
odd parent rank, keeping Q, G, and the full profile synchronized. -/
theorem iwaniecPaperQ_recursion_parameter (n : Nat) {level s : Real}
    (hs : iwaniecAuxGStart (n + 1) ≤ s) :
    iwaniecPaperQ (n + 1) level s =
        iwaniecPaperQ (n + 1) level (max (iwaniecCorollaryThreeDomainStart n) s) ∧
      iwaniecAuxG (n + 1) (max (iwaniecCorollaryThreeDomainStart n) s) = iwaniecAuxG (n + 1) s ∧
      iwaniecParitySieveProfile (n + 1) (max (iwaniecCorollaryThreeDomainStart n) s) =
        iwaniecParitySieveProfile (n + 1) s := by
  by_cases hn : Even n
  · have hn1 : ¬Even (n + 1) := by simp only [Nat.even_add_one, not_not]; exact hn
    have hstart : iwaniecCorollaryThreeDomainStart n = 3 := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hn]
    have hs1 : 1 ≤ s := by simpa [iwaniecAuxGStart, hn1] using hs
    rw [hstart]
    by_cases hs3 : 3 ≤ s
    · rw [max_eq_right hs3]
      exact ⟨rfl, rfl, rfl⟩
    · have hsle : s ≤ 3 := le_of_not_ge hs3
      rw [max_eq_left hsle]
      refine ⟨iwaniecPaperQ_odd_initial hn1 level hs1 hsle, ?_, ?_⟩
      · simp only [iwaniecAuxG, hn1, if_false]
        rw [iwaniecAuxUpper_initial (le_refl 3), iwaniecAuxUpper_initial hsle]
      · simp only [iwaniecParitySieveProfile, hn1, if_false]
        exact (iwaniecOddSieveSeries_eq_three hs1 hsle).symm
  · have hstart : iwaniecCorollaryThreeDomainStart n = 2 := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hn]
    have hs2 : 2 ≤ s := by simpa [iwaniecAuxGStart, Nat.even_add_one, hn] using hs
    rw [hstart, max_eq_right hs2]
    exact ⟨rfl, rfl, rfl⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecParityProfileRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem iwaniecParitySieveProfile_kernel_integrable (rank : Nat) {s : Real}
    (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    IntegrableOn (fun t : Real => iwaniecParitySieveProfile rank (t - 1) / (t - 1)) (Set.Ioi s) := by
  by_cases hr : Even rank
  · have hs3 : 3 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hr] at hs
      exact hs
    simpa only [iwaniecParitySieveProfile, hr, if_true, iwaniecEvenSeriesKernel] using!
      integrableOn_iwaniecEvenSeriesKernel_Ioi hs3
  · have hs2 : 2 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hr] at hs
      exact hs
    simpa only [iwaniecParitySieveProfile, hr, if_false, iwaniecOddSeriesKernel] using!
      integrableOn_iwaniecOddSeriesKernel_Ioi hs2

/-- Equations (3.6)--(3.7) in the precise successor-parity form used in
the Q induction. The even parent's g2 term is retained. -/
theorem iwaniecParitySieveProfile_successor_tail (rank : Nat) {s : Real}
    (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    iwaniecParitySieveProfile (rank + 1) s =
      (∫ t in Set.Ioi s, iwaniecParitySieveProfile rank (t - 1) / (t - 1)) +
      if Even (rank + 1) then iwaniecGTwo s else 0 := by
  by_cases hr : Even rank
  · have hs3 : 3 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hr] at hs
      exact hs
    simpa only [iwaniecParitySieveProfile, Nat.even_add_one, hr, not_true_eq_false,
      if_true, if_false, add_zero] using iwaniecOddSieveSeries_eq_integral_Ioi hs3
  · have hs2 : 2 ≤ s := by
      norm_num [iwaniecCorollaryThreeDomainStart, iwaniecAuxGStart, hr] at hs
      exact hs
    simpa only [iwaniecParitySieveProfile, Nat.even_add_one, hr, not_false_eq_true,
      if_true, if_false] using iwaniecEvenSieveSeries_eq_integral_Ioi_add_gTwo hs2

/-- The literal finite main integral is bounded by the full successor
profile. This is a consequence of the proved improper-integral equations,
not an assumption about a truncated rank sum. -/
theorem iwaniecParitySieveProfile_finite_integral_bound (rank : Nat) {s T : Real}
    (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) (hsT : s ≤ T) (hT : 4 ≤ T) :
    (∫ t in s..T, iwaniecParitySieveProfile rank (t - 1) / (t - 1)) +
      (if Even (rank + 1) then iwaniecGTwo s else 0) ≤ iwaniecParitySieveProfile (rank + 1) s := by
  have hdiff := integral_Ioi_sub_Ioi (iwaniecParitySieveProfile_kernel_integrable rank hs) hsT
  have hleft := iwaniecParitySieveProfile_successor_tail rank hs
  have hright := iwaniecParitySieveProfile_successor_tail rank (hs.trans hsT)
  rw [iwaniecGTwo_eq_zero_of_four_le hT, ite_self, add_zero] at hright
  have hnonneg := iwaniecParitySieveProfile_nonneg (rank + 1) (by linarith : 2 ≤ T)
  linarith only [hdiff, hleft, hright, hnonneg]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQChildMainBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperQChild_main_eq_source (rank : Nat) {level : Real}
    (hy : 1 < level) {p : Nat} (hp : p.Prime) :
    iwaniecPaperQChildMainTerm rank level p =
      iwaniecParityReciprocalLogWeight rank (Real.log level) p / (p : Real) := by
  have hp0 : (0 : Real) < p := by exact_mod_cast hp.pos
  unfold iwaniecPaperQChildMainTerm
  rw [iwaniecPaperChild_logParameter (zero_lt_one.trans hy) hp,
    Real.log_div (zero_lt_one.trans hy).ne' hp0.ne']
  rfl

theorem iwaniecCorollaryOneMain_exp_endpoints (rank : Nat) {L s T : Real}
    (hL : L ≠ 0) (hs : s ≠ 0) (hT : T ≠ 0) :
    iwaniecCorollaryOneMain rank L (Real.exp (L / T)) (Real.exp (L / s)) =
      (∫ t in s..T, iwaniecParitySieveProfile rank (t - 1) / (t - 1)) / L := by
  have hqs : L / (L / s) = s := by field_simp [hL, hs]
  have hqT : L / (L / T) = T := by field_simp [hL, hT]
  unfold iwaniecCorollaryOneMain
  rw [Real.log_exp, Real.log_exp, hqs, hqT]
  ring

/-- Effective Corollary 1 on the exact Q band. The xi-1 lower cutoff
is included into the real-endpoint xi interval, and its orientation is
proved before the finite integral is used. -/
theorem exists_iwaniecPaperQBand_child_main_integral_bound :
    ∃ K : Real, 0 < K ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        iwaniecPaperQChildMainTerm rank level p) ≤
      (∫ t in s..iwaniecPaperXi level, iwaniecParitySieveProfile rank (t - 1) / (t - 1)) / Real.log level +
        K * iwaniecParityReciprocalLogWeight rank (Real.log level) (Real.exp (Real.log level / s)) *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)) := by
  obtain ⟨K, hK, hsource⟩ := exists_iwaniecPrimeWeightedCorollaryOne_effective
  refine ⟨K, hK, ?_⟩
  intro rank level s hy hξ hs hsξ
  have hL := Real.log_pos hy
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hs0 : 0 < s := by linarith
  have hξ0 : 0 < iwaniecPaperXi level := by linarith [iwaniecAuxSZero_large]
  have hξsub : 0 < iwaniecPaperXi level - 1 := by linarith [iwaniecAuxSZero_large]
  let B := Real.exp (Real.log level / iwaniecPaperXi level)
  let A := Real.exp (Real.log level / s)
  let R := Real.exp (Real.log level / (iwaniecPaperXi level - 1))
  have hB : 2 ≤ B := iwaniecCorollaryThree_left_cutoff_two hy hξ
  have hBA : B ≤ A := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hs0 hsξ)
  have hBR : B ≤ R := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hξsub (by linarith))
  have hstart : 0 < iwaniecParityProfileStart rank + 1 := by
    linarith [one_le_iwaniecParityProfileStart rank]
  have hcut : A ≤ Real.exp (Real.log level / (iwaniecParityProfileStart rank + 1)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le hstart hs)
  have hnonneg : ∀ x ∈ Set.Icc B A, 0 ≤ iwaniecParityReciprocalLogWeight rank (Real.log level) x := by
    intro x hx
    exact iwaniecParityReciprocalLogWeight_nonneg rank hL
      ⟨by linarith [hx.1], hx.2.trans hcut⟩
  have hsum := iwaniecStrictPrimeBand_weighted_le_real
    (iwaniecParityReciprocalLogWeight rank (Real.log level)) hB hBA hBR hnonneg
  have heq : (∑ p ∈ iwaniecStrictPrimeBand R A, iwaniecPaperQChildMainTerm rank level p) =
      ∑ p ∈ iwaniecStrictPrimeBand R A, iwaniecParityReciprocalLogWeight rank (Real.log level) p / (p : Real) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact iwaniecPaperQChild_main_eq_source rank hy
      (mem_iwaniecStrictPrimePool.mp (Finset.mem_filter.mp hp).1).1
  have hsourceBound := hsource rank (Real.log level) B A hL hB hBA hcut
  have hupper := (le_abs_self
    (iwaniecPrimeReciprocalWeightedRealInterval (iwaniecParityReciprocalLogWeight rank (Real.log level)) B A -
      iwaniecCorollaryOneMain rank (Real.log level) B A)).trans hsourceBound
  rw [iwaniecCorollaryOneMain_exp_endpoints rank hL.ne' hs0.ne' hξ0.ne'] at hupper
  dsimp only [B] at hupper
  rw [Real.log_exp] at hupper
  rw [heq]
  linarith only [hsum, hupper]

/-- The full successor profile now consumes the finite main integral,
with the matching g2 correction ready for Lemma 16. -/
theorem exists_iwaniecPaperQBand_child_main_profile_bound :
    ∃ K : Real, 0 < K ∧ ∀ (rank : Nat) (level s : Real), 1 < level →
      iwaniecAuxSZero ≤ iwaniecPaperXi level →
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      (∑ p ∈ iwaniecStrictPrimeBand
        (Real.exp (Real.log level / (iwaniecPaperXi level - 1))) (Real.exp (Real.log level / s)),
        iwaniecPaperQChildMainTerm rank level p) +
        (if Even (rank + 1) then iwaniecGTwo s else 0) / Real.log level ≤
      iwaniecParitySieveProfile (rank + 1) s / Real.log level +
        K * iwaniecParityReciprocalLogWeight rank (Real.log level) (Real.exp (Real.log level / s)) *
          Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)) := by
  obtain ⟨K, hK, hmain⟩ := exists_iwaniecPaperQBand_child_main_integral_bound
  refine ⟨K, hK, ?_⟩
  intro rank level s hy hξ hs hsξ
  have hm := hmain rank level s hy hξ hs hsξ
  have hp := div_le_div_of_nonneg_right
    (iwaniecParitySieveProfile_finite_integral_bound rank hs hsξ
      (by linarith [iwaniecAuxSZero_large] : 4 ≤ iwaniecPaperXi level)) (Real.log_pos hy).le
  rw [add_div] at hp
  linarith only [hm, hp]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQMiddleExpansion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Lemma 16 with its actual parity and quartic support. No exponential
base error is charged when s>=4 or the parent rank is odd. -/
theorem exists_iwaniecPaperQ_d2_correction_bound :
    ∃ D : Real, 0 < D ∧ ∀ (rank : Nat) (level s : Real), 1 < level → 2 ≤ s →
      Real.exp Real.eulerMascheroniConstant * (if Even rank then iwaniecPaperD2 level s else 0) ≤
        (if Even rank then iwaniecGTwo s else 0) / Real.log level +
        if Even rank ∧ s < 4 then D * Real.exp (-Real.sqrt (Real.log level / 6)) else 0 := by
  obtain ⟨D, hD, hbase⟩ := exists_iwaniecLemma16_constant
  refine ⟨D, hD, ?_⟩
  intro rank level s hy hs
  by_cases hr : Even rank
  · simp only [hr, if_true, true_and]
    by_cases hs4 : s < 4
    · rw [if_pos hs4]
      exact (hbase level s hy hs).le
    · rw [if_neg hs4, iwaniecPaperD2_eq_zero_of_four_le hy (le_of_not_gt hs4),
        iwaniecGTwo_eq_zero_of_four_le (le_of_not_gt hs4)]
      norm_num
  · simp [hr]

/-- The combined middle-rank estimate on printed page 24, before its
last error absorption. Every prime sum and correction is consumed here;
the remaining induction hypothesis is the literal rank-r Q statement. -/
theorem exists_iwaniecPaperQ_middle_expansion :
    ∃ Kmain Kerr D : Real, 0 < Kmain ∧ 0 < Kerr ∧ 0 < D ∧
      ∀ (C : Real) (rank : Nat) (level s : Real), 0 ≤ C → 1 < level →
        iwaniecAuxSZero ≤ iwaniecPaperXi level →
        iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level - 1 →
        (∀ y t : Real, 1 < y → iwaniecAuxGStart rank ≤ t → t ≤ iwaniecPaperXi y →
          Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank y t <
            iwaniecPaperQMajorant C rank y t) →
        Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (rank + 1) level s ≤
          iwaniecParitySieveProfile (rank + 1) s / Real.log level +
          Kmain * iwaniecParityReciprocalLogWeight rank (Real.log level) (Real.exp (Real.log level / s)) *
            Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)) +
          (C * ((rank : Real) / ((rank : Real) + 1))) *
            ((iwaniecAuxWeightPower level (max iwaniecAuxSZero s) * iwaniecAuxG (rank + 1) s /
              Real.log level ^ 2) *
              (1 + 100 * Kerr * iwaniecPaperXi level ^ 2 *
                Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)))) +
          (if Even (rank + 1) ∧ s < 4 then D * Real.exp (-Real.sqrt (Real.log level / 6)) else 0) +
          Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (rank + 1) level (iwaniecPaperXi level - 1) := by
  obtain ⟨Kmain, hKmain, hmain⟩ := exists_iwaniecPaperQBand_child_main_profile_bound
  obtain ⟨Kerr, hKerr, herror⟩ := exists_iwaniecPaperQBand_child_error_bound
  obtain ⟨D, hD, hbase⟩ := exists_iwaniecPaperQ_d2_correction_bound
  refine ⟨Kmain, Kerr, D, hKmain, hKerr, hD, ?_⟩
  intro C rank level s hC hy hξ hs hsT hIH
  have hsξ : s ≤ iwaniecPaperXi level := by linarith only [hsT]
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hT : 4 ≤ iwaniecPaperXi level - 1 := by linarith [iwaniecAuxSZero_large]
  have hsum := iwaniecPaperQ_child_sum_le rank hy hξ hs hIH
  have hm := hmain rank level s hy hξ hs hsξ
  have he := mul_le_mul_of_nonneg_left (herror rank level s hy hξ hs hsξ)
    (show 0 ≤ C * ((rank : Real) / ((rank : Real) + 1)) by positivity)
  have hd := hbase (rank + 1) level s hy hs2
  rw [iwaniecPaperQ_successor_band_recursion rank hy hs hsT hT, mul_add, mul_add]
  linarith only [hsum, hm, he, hd]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryComparisonKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecMExtended_initial_explicit
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    iwaniecMExtended s = 2 * Real.exp Real.eulerMascheroniConstant *
      (1 - Real.log (s - 1)) := by
  rw [iwaniecMExtended_of_le_three hs.2, iwaniecSieveNormalizationC_value,
    iwaniecEvenSieveSeries_explicit hs.1 (hs.2.trans (by norm_num))]
  ring

theorem iwaniecMExtended_window_identity {s : Real} (hs : 3 ≤ s) :
    (s - 1) * iwaniecMExtended s = ∫ x in (s - 1)..s, iwaniecMExtended x := by
  have hz : iwaniecMConservation s = 0 := by
    rcases hs.eq_or_lt with rfl | hlt
    · exact iwaniecMConservation_three_eq_zero
    · exact iwaniecMConservation_eq_zero_of_three_lt hlt
  unfold iwaniecMConservation at hz
  rw [iwaniecMPrimitive_sub_shift_eq_window hs] at hz
  exact sub_eq_zero.mp hz

theorem iwaniecMExtended_lt_four_aux_initial
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    iwaniecMExtended s < 4 * iwaniecAuxM s := by
  have hden : 0 < s - 1 := by linarith [hs.1]
  have hinv : (1 / 2 : Real) ≤ 1 / (s - 1) := by
    rw [le_div_iff₀ hden]
    linarith [hs.2]
  have hlogLow := Real.log_nonneg (show 1 ≤ s - 1 by linarith [hs.1])
  have hlogHigh := Real.log_le_sub_one_of_pos hden
  have hMlower : (3 / 2 : Real) ≤ iwaniecAuxM s := by
    rw [iwaniecAuxM_initial hs.2]
    linarith [hs.2]
  have he : Real.exp Real.eulerMascheroniConstant < 3 :=
    (Real.exp_lt_exp.mpr (show Real.eulerMascheroniConstant < 1 by
      linarith [Real.eulerMascheroniConstant_lt_two_thirds])).trans Real.exp_one_lt_three
  have hMupper : iwaniecMExtended s ≤ 2 * Real.exp Real.eulerMascheroniConstant := by
    rw [iwaniecMExtended_initial_explicit hs]
    have hePos := Real.exp_pos Real.eulerMascheroniConstant
    nlinarith
  linarith


end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The first-contact argument of source Lemma 7, applied to the actual
ordinary and auxiliary M functions, with their two distinct kernels. -/
theorem iwaniecMExtended_lt_four_aux {s : Real} (hs : 2 ≤ s) :
    iwaniecMExtended s < 4 * iwaniecAuxM s := by
  by_contra hnot
  have hsBad : 4 * iwaniecAuxM s ≤ iwaniecMExtended s := le_of_not_gt hnot
  have hsHigh : 3 < s := by
    by_contra hnotHigh
    have hi := iwaniecMExtended_lt_four_aux_initial ⟨hs, le_of_not_gt hnotHigh⟩
    linarith
  let gap := fun t : Real => iwaniecMExtended t - 4 * iwaniecAuxM t
  let bad : Set Real := Set.Icc 3 s ∩ gap ⁻¹' Set.Ici 0
  have hgapCont : ContinuousOn gap (Set.Ici (2 : Real)) :=
    iwaniecMExtended_continuousOn.sub (continuousOn_const.mul iwaniecAuxM_continuousOn)
  have hcont : ContinuousOn gap (Set.Icc (3 : Real) s) := by
    apply hgapCont.mono
    intro x hx
    change (2 : Real) ≤ x
    linarith [hx.1]
  have hclosed : IsClosed bad :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  have hnonempty : bad.Nonempty := ⟨s, ⟨⟨hsHigh.le, le_rfl⟩, sub_nonneg.mpr hsBad⟩⟩
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast hnonempty
  have haThree : 3 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have haContact : 4 * iwaniecAuxM a ≤ iwaniecMExtended a := sub_nonneg.mp ha.1.2
  have hbefore : ∀ x : Real, 2 ≤ x → x < a → iwaniecMExtended x < 4 * iwaniecAuxM x := by
    intro x hxTwo hxa
    by_cases hxThree : x ≤ 3
    · exact iwaniecMExtended_lt_four_aux_initial ⟨hxTwo, hxThree⟩
    · by_contra hxNot
      have hxBad : x ∈ bad :=
        ⟨⟨(lt_of_not_ge hxThree).le, hxa.le.trans haUpper⟩, sub_nonneg.mpr (le_of_not_gt hxNot)⟩
      have hax := ha.2 hxBad
      linarith
  have hOldInt := iwaniecMExtended_intervalIntegrable
    (a := a - 1) (b := a) (by linarith) (by linarith)
  have hNewInt : IntervalIntegrable (fun x => 4 * iwaniecAuxM x) volume (a - 1) a := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_const.mul iwaniecAuxM_continuousOn).mono
    intro x hx
    rw [Set.uIcc_of_le (show a - 1 ≤ a by linarith)] at hx
    change (2 : Real) ≤ x
    linarith [hx.1]
  have hIntegral := intervalIntegral.integral_mono_on_of_le_Ioo
    (show a - 1 ≤ a by linarith) hOldInt hNewInt
    (fun x hx => (hbefore x (by linarith [hx.1]) hx.2).le)
  rw [intervalIntegral.integral_const_mul] at hIntegral
  rw [← iwaniecMExtended_window_identity haThree] at hIntegral
  have hstrict := mul_lt_mul_of_pos_left (iwaniecAuxM_unweighted_window_lt haThree)
    (show (0 : Real) < 4 by norm_num)
  have hcontact := mul_le_mul_of_nonneg_left haContact (show 0 ≤ a - 1 by linarith)
  nlinarith

theorem iwaniecMExtended_le_four_aux {s : Real} (hs : 2 ≤ s) :
    iwaniecMExtended s ≤ 4 * iwaniecAuxM s := (iwaniecMExtended_lt_four_aux hs).le

theorem iwaniecParitySieveProfile_le_MExtended (rank : Nat) {s : Real} (hs : 2 ≤ s) :
    iwaniecParitySieveProfile rank s ≤ iwaniecMExtended s := by
  have hf := iwaniecEvenSieveSeries_nonneg hs
  have hF := iwaniecOddSieveSeries_nonneg (show 1 ≤ s by linarith)
  by_cases hsHigh : 3 ≤ s
  · rw [iwaniecMExtended_of_three_le hsHigh]
    unfold iwaniecParitySieveProfile
    split <;> linarith
  · have hsLow : s ≤ 3 := (lt_of_not_ge hsHigh).le
    rw [iwaniecMExtended_of_le_three hsLow]
    have hC : 3 ≤ iwaniecSieveNormalizationC := by
      unfold iwaniecSieveNormalizationC
      have hnonneg := iwaniecOddSieveSeries_nonneg (s := 3) (by norm_num)
      linarith
    unfold iwaniecParitySieveProfile
    split
    · linarith
    · rw [iwaniecOddSieveSeries_eq_three (by linarith) hsLow]
      unfold iwaniecSieveNormalizationC
      linarith

/-- The source Lemma 7 majorant for every parity profile. -/
theorem iwaniecParitySieveProfile_lt_four_aux (rank : Nat) {s : Real} (hs : 2 ≤ s) :
    iwaniecParitySieveProfile rank s < 4 * iwaniecAuxM s :=
  (iwaniecParitySieveProfile_le_MExtended rank hs).trans_lt (iwaniecMExtended_lt_four_aux hs)

theorem iwaniecParitySieveProfile_lt_twelve_auxG
    (rank auxRank : Nat) {s : Real} (hs : 2 ≤ s) :
    iwaniecParitySieveProfile rank s < 12 * iwaniecAuxG auxRank s := by
  have hprofile := iwaniecParitySieveProfile_lt_four_aux rank hs
  have hG := (iwaniecAuxG_bounds auxRank hs).1
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQPrimeEndpoint -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecParitySieveProfile_le_twelve_auxG_exactDomain (rank : Nat) {s : Real}
    (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecParitySieveProfile rank s ≤ 12 * iwaniecAuxG rank s := by
  by_cases hs2 : 2 ≤ s
  · exact (iwaniecParitySieveProfile_lt_twelve_auxG rank rank hs2).le
  · have hr : ¬Even rank := by
      intro hr
      have hh : 2 ≤ s := by simpa only [iwaniecAuxGStart, if_pos hr] using hs
      exact hs2 hh
    have hs1 : 1 ≤ s := by simpa only [iwaniecAuxGStart, if_neg hr] using hs
    have hthree := (iwaniecParitySieveProfile_lt_twelve_auxG rank rank (s := 3) (by norm_num)).le
    simp only [iwaniecParitySieveProfile, iwaniecAuxG, if_neg hr] at hthree ⊢
    rw [iwaniecOddSieveSeries_eq_three hs1 (by linarith), iwaniecAuxUpper_initial (by linarith)]
    rwa [iwaniecAuxUpper_initial (le_refl 3)] at hthree

theorem iwaniecParitySieveProfile_shift_bound (rank : Nat) {s : Real}
    (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    iwaniecParitySieveProfile rank (s - 1) ≤ 96 * s ^ 2 * iwaniecAuxG (rank + 1) s := by
  have hstart : iwaniecAuxGStart rank ≤ s - 1 := by
    unfold iwaniecCorollaryThreeDomainStart at hs
    linarith only [hs]
  have hf := iwaniecParitySieveProfile_le_twelve_auxG_exactDomain rank hstart
  have hG := mul_le_mul_of_nonneg_left (iwaniecAuxG_shift_le_eight_square_exactDomain rank hs)
    (by norm_num : (0 : Real) ≤ 12)
  exact hf.trans (by convert hG using 1 <;> ring)

theorem iwaniecAuxGStart_le_recursion_start (rank : Nat) :
    iwaniecAuxGStart (rank + 1) ≤ iwaniecCorollaryThreeDomainStart rank := by
  by_cases hr : Even rank <;>
    norm_num [iwaniecAuxGStart, iwaniecCorollaryThreeDomainStart, Nat.even_add_one, hr]

theorem iwaniecParityReciprocalLogWeight_exp_endpoint (rank : Nat) {L s : Real}
    (hL : L ≠ 0) (hs : s ≠ 0) :
    iwaniecParityReciprocalLogWeight rank L (Real.exp (L / s)) =
      iwaniecParitySieveProfile rank (s - 1) / (L - L / s) := by
  have hquot : L / (L / s) = s := by field_simp [hL, hs]
  simp only [iwaniecParityReciprocalLogWeight, iwaniecReciprocalLogWeight, Real.log_exp, hquot]

/-- The actual endpoint weight of effective Corollary 1, bounded in
the successor G scale on the whole parity-dependent recursion domain. -/
theorem iwaniecQ_prime_endpoint_bound (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecCorollaryThreeDomainStart rank ≤ s) :
    iwaniecParityReciprocalLogWeight rank (Real.log level) (Real.exp (Real.log level / s)) ≤
      192 * s ^ 2 * iwaniecAuxG (rank + 1) s / Real.log level := by
  let L := Real.log level
  have hL : 0 < L := Real.log_pos hy
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hs0 : 0 < s := by linarith
  have hdiv : L / s ≤ L / 2 := div_le_div_of_nonneg_left hL.le (by norm_num) hs2
  have hden : 0 < L - L / s := by linarith
  have hhalf : L / 2 ≤ L - L / s := by linarith
  have hG := (iwaniecAuxG_pos_exactDomain (rank + 1)
    ((iwaniecAuxGStart_le_recursion_start rank).trans hs)).le
  rw [iwaniecParityReciprocalLogWeight_exp_endpoint rank hL.ne' hs0.ne']
  calc
    _ ≤ (96 * s ^ 2 * iwaniecAuxG (rank + 1) s) / (L - L / s) :=
      div_le_div_of_nonneg_right (iwaniecParitySieveProfile_shift_bound rank hs) hden.le
    _ ≤ (96 * s ^ 2 * iwaniecAuxG (rank + 1) s) / (L / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = _ := by dsimp [L]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiErrorAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniec_exp_two_sub_power_tendsto_zero {c : Real} (hc : 0 < c) :
    Tendsto (fun t : Real => Real.exp (2 * t - c * t ^ (11 / 10 : Real))) atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le)) ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : Real),
    (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1 / 10)).eventually_ge_atTop (3 / c)] with t ht hp
  have ht0 : 0 < t := by linarith
  have hthree : 3 ≤ t ^ (1 / 10 : Real) * c := (div_le_iff₀ hc).mp hp
  have hpow : t ^ (11 / 10 : Real) = t * t ^ (1 / 10 : Real) := by
    rw [show (11 / 10 : Real) = 1 + 1 / 10 by norm_num, Real.rpow_add ht0, Real.rpow_one]
  have hm : 3 * t ≤ c * t ^ (11 / 10 : Real) := by
    have h := mul_le_mul_of_nonneg_right hthree ht0.le
    rw [hpow]
    nlinarith
  exact Real.exp_le_exp.mpr (by linarith)

theorem tendsto_iwaniecLogLogThree_atTop :
    Tendsto (fun y : Real => Real.log (Real.log (3 * y))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : Real) < 3)))

theorem iwaniecPaperXi_root_ratio {y : Real} (hy : 1 < y)
    (hu : 0 < Real.log (Real.log (3 * y))) :
    Real.sqrt (Real.log y / iwaniecPaperXi y) = (Real.log (Real.log (3 * y))) ^ (11 / 10 : Real) := by
  have hlog := Real.log_pos hy
  have hp := Real.rpow_pos_of_pos hu (11 / 5 : Real)
  have hratio : Real.log y / iwaniecPaperXi y = (Real.log (Real.log (3 * y))) ^ (11 / 5 : Real) := by
    unfold iwaniecPaperXi
    field_simp [hlog.ne', hp.ne']
  rw [hratio, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
  norm_num

theorem iwaniecPaperXi_le_exp_loglog {y : Real} (hy : 1 < y)
    (hu : 1 ≤ Real.log (Real.log (3 * y))) :
    iwaniecPaperXi y ≤ Real.exp (Real.log (Real.log (3 * y))) := by
  have hy0 : 0 < y := by linarith
  have hlog := Real.log_pos hy
  have h3 : 1 < 3 * y := by linarith
  have hp : 1 ≤ (Real.log (Real.log (3 * y))) ^ (11 / 5 : Real) :=
    Real.one_le_rpow hu (by norm_num)
  calc
    _ ≤ Real.log y := div_le_self hlog.le hp
    _ ≤ Real.log (3 * y) := Real.log_le_log hy0 (by linarith)
    _ = _ := (Real.exp_log (Real.log_pos h3)).symm

/-- The paper's exact xi(y) and logarithmic cutoff are retained. This
scalar estimate includes the original coefficient-one case below. -/
theorem tendsto_iwaniecXi_error_factor {c : Real} (hc : 0 < c) :
    Tendsto (fun y : Real => iwaniecPaperXi y ^ 2 *
      Real.exp (-c * Real.sqrt (Real.log y / iwaniecPaperXi y))) atTop (nhds 0) := by
  have hlim := (iwaniec_exp_two_sub_power_tendsto_zero hc).comp tendsto_iwaniecLogLogThree_atTop
  apply squeeze_zero' (Filter.Eventually.of_forall (fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) _ hlim
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_iwaniecLogLogThree_atTop.eventually_ge_atTop 1] with y hy hu
  have hu0 : 0 < Real.log (Real.log (3 * y)) := by linarith
  have hxi0 : 0 ≤ iwaniecPaperXi y := div_nonneg (Real.log_pos hy).le (Real.rpow_nonneg hu0.le _)
  have hsq := pow_le_pow_left₀ hxi0 (iwaniecPaperXi_le_exp_loglog hy hu) 2
  rw [iwaniecPaperXi_root_ratio hy hu0]
  calc
    _ ≤ (Real.exp (Real.log (Real.log (3 * y)))) ^ 2 *
        Real.exp (-c * (Real.log (Real.log (3 * y))) ^ (11 / 10 : Real)) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = _ := by
      rw [pow_two, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- The original error factor in Iwaniec's Corollary 3 tends to zero. -/
theorem tendsto_iwaniecXi_unit_error_factor :
    Tendsto (fun y : Real => iwaniecPaperXi y ^ 2 *
      Real.exp (-Real.sqrt (Real.log y / iwaniecPaperXi y))) atTop (nhds 0) := by
  simpa only [neg_one_mul] using tendsto_iwaniecXi_error_factor (c := 1) (by norm_num)

theorem eventually_iwaniecXi_source_error_absorbed {C : Real} (hC : 0 ≤ C) :
    ∀ᶠ y : Real in atTop, 100 * C * iwaniecPaperXi y ^ 2 *
      Real.exp (-Real.sqrt (Real.log y / iwaniecPaperXi y)) ≤ 1 := by
  have h := tendsto_iwaniecXi_unit_error_factor.const_mul (100 * C)
  simp only [mul_zero] at h
  have he := h.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [he] with y hy
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecInductionExponentialError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem iwaniec_exp_linear_sub_power_tendsto_zero (k : Real) {c : Real} (hc : 0 < c) :
    Tendsto (fun t : Real => Real.exp (k * t - c * t ^ (11 / 10 : Real))) atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le)) ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : Real),
    (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1 / 10)).eventually_ge_atTop ((k + 1) / c)]
    with t ht hp
  have ht0 : 0 < t := by linarith
  have hcoef : k + 1 ≤ t ^ (1 / 10 : Real) * c := (div_le_iff₀ hc).mp hp
  have hpow : t ^ (11 / 10 : Real) = t * t ^ (1 / 10 : Real) := by
    rw [show (11 / 10 : Real) = 1 + 1 / 10 by norm_num, Real.rpow_add ht0, Real.rpow_one]
  have hscaled := mul_le_mul_of_nonneg_right hcoef ht0.le
  apply Real.exp_le_exp.mpr
  rw [hpow]
  nlinarith only [hscaled]

theorem tendsto_iwaniecXi_log_weighted_error (d : Nat) {c : Real} (hc : 0 < c) :
    Tendsto (fun y : Real => Real.log y ^ d * iwaniecPaperXi y ^ 2 *
      Real.exp (-c * Real.sqrt (Real.log y / iwaniecPaperXi y))) atTop (nhds 0) := by
  have hlim := (iwaniec_exp_linear_sub_power_tendsto_zero ((d : Real) + 2) hc).comp
    tendsto_iwaniecLogLogThree_atTop
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1 : Real)] with y hy
    have hL := (Real.log_pos hy).le
    positivity
  · filter_upwards [eventually_gt_atTop (1 : Real), tendsto_iwaniecLogLogThree_atTop.eventually_ge_atTop 1]
      with y hy hu
    let u := Real.log (Real.log (3 * y))
    have hu0 : 0 < u := by dsimp [u]; linarith
    have hL0 : 0 ≤ Real.log y := (Real.log_pos hy).le
    have hLexp : Real.log y ≤ Real.exp u := by
      have hh := Real.log_le_log (show 0 < y by linarith) (show y ≤ 3 * y by linarith)
      simpa only [u, Real.exp_log (Real.log_pos (show 1 < 3 * y by linarith))] using hh
    have hXi0 : 0 ≤ iwaniecPaperXi y := div_nonneg hL0 (Real.rpow_nonneg hu0.le _)
    have hXi := iwaniecPaperXi_le_exp_loglog hy hu
    have hprod := mul_le_mul (pow_le_pow_left₀ hL0 hLexp d)
      (pow_le_pow_left₀ hXi0 hXi 2) (sq_nonneg _) (pow_nonneg (Real.exp_pos u).le d)
    have hscaled := mul_le_mul_of_nonneg_right hprod
      (Real.exp_pos (-c * Real.sqrt (Real.log y / iwaniecPaperXi y))).le
    rw [iwaniecPaperXi_root_ratio hy hu0] at hscaled ⊢
    calc
      _ ≤ Real.exp u ^ d * Real.exp u ^ 2 * Real.exp (-c * u ^ (11 / 10 : Real)) := hscaled
      _ = Real.exp (((d : Real) + 2) * u - c * u ^ (11 / 10 : Real)) := by
        rw [← pow_add, ← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        congr 1
        ring

/-- The exact small exponential factor required by source equation (4.2),
not merely its qualitative convergence to zero. -/
theorem eventually_iwaniec_source_four_two :
    ∀ᶠ y : Real in atTop, 1 < y ∧
      200 * iwaniecPaperXi y ^ 2 * Real.exp (-Real.sqrt (Real.log y / iwaniecPaperXi y)) <
        (Real.log y ^ 2)⁻¹ := by
  have hlim := (tendsto_iwaniecXi_log_weighted_error 2 (c := 1) (by norm_num)).const_mul 200
  simp only [neg_one_mul, mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (1 : Real), hlim.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))]
    with y hy hh
  refine ⟨hy, ?_⟩
  rw [← one_div]
  apply (lt_div_iff₀ (sq_pos_of_pos (Real.log_pos hy))).mpr
  nlinarith only [hh]

theorem eventually_iwaniecXi_error_le_inv_log_sq (C : Real) :
    ∀ᶠ y : Real in atTop, 1 < y ∧
      C * iwaniecPaperXi y ^ 2 * Real.exp (-Real.sqrt (Real.log y / iwaniecPaperXi y)) ≤
        (Real.log y ^ 2)⁻¹ := by
  have hlim := (tendsto_iwaniecXi_log_weighted_error 2 (c := 1) (by norm_num)).const_mul C
  simp only [neg_one_mul, mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (1 : Real), hlim.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))]
    with y hy hh
  refine ⟨hy, ?_⟩
  rw [← one_div]
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos hy))).mpr
  nlinarith only [hh]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQErrorAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniecQ_prime_error_absorbed {K : Real} (hK : 0 ≤ K) :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecCorollaryThreeDomainStart rank ≤ s → s ≤ iwaniecPaperXi level →
      K * iwaniecParityReciprocalLogWeight rank (Real.log level) (Real.exp (Real.log level / s)) *
        Real.exp (-Real.sqrt (Real.log level / iwaniecPaperXi level)) ≤
          iwaniecAuxG (rank + 1) s / Real.log level ^ 4 := by
  have hlim := (tendsto_iwaniecXi_log_weighted_error 3 (c := 1) (by norm_num)).const_mul (192 * K)
  simp only [neg_one_mul, mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (1 : Real),
    hlim.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))] with level hy hsmall
  refine ⟨hy, ?_⟩
  intro rank s hs hsξ
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let E := Real.exp (-Real.sqrt (L / ξ))
  have hL : 0 < L := Real.log_pos hy
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hs2 := (iwaniecCorollaryThreeDomainStart_bounds rank).1.trans hs
  have hsq : s ^ 2 ≤ ξ ^ 2 := by dsimp [ξ]; nlinarith only [hs2, hsξ]
  have hG := (iwaniecAuxG_pos_exactDomain (rank + 1)
    ((iwaniecAuxGStart_le_recursion_start rank).trans hs)).le
  have hendpoint := (iwaniecQ_prime_endpoint_bound rank hy hs).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : Real) ≤ 192)) hG) hL.le)
  have hnormal : 192 * K * ξ ^ 2 * E / L ≤ 1 / L ^ 4 := by
    apply (div_le_div_iff₀ hL (pow_pos hL 4)).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall.le hL.le
    change 192 * K * (L ^ 3 * ξ ^ 2 * E) * L ≤ 1 * L at hh
    nlinarith only [hh]
  calc
    _ ≤ K * (192 * ξ ^ 2 * iwaniecAuxG (rank + 1) s / L) * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hendpoint hK) hE
    _ = (192 * K * ξ ^ 2 * E / L) * iwaniecAuxG (rank + 1) s := by ring
    _ ≤ (1 / L ^ 4) * iwaniecAuxG (rank + 1) s := mul_le_mul_of_nonneg_right hnormal hG
    _ = _ := by dsimp [L]; ring

/-- Source (4.3), with coefficient one: the fixed-rank endpoint is
uniform over parity and is used only after its positive lower anchor. -/
theorem eventually_iwaniec_source_four_three {D : Real} (hD : 0 ≤ D) :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ rank : Nat,
      D * Real.exp (-Real.sqrt (Real.log level / 6)) <
        iwaniecAuxG rank 4 / Real.log level ^ 4 := by
  let m := iwaniecAuxM 4 / 3
  have hm : 0 < m := div_pos (iwaniecAuxM_pos (by norm_num)) (by norm_num)
  have hlim := (tendsto_iwaniecXi_log_weighted_error 4 (c := 1) (by norm_num)).const_mul D
  simp only [neg_one_mul, mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (1 : Real),
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop 6,
    hlim.eventually (Iio_mem_nhds hm)] with level hy hξ hsmall
  refine ⟨hy, ?_⟩
  intro rank
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let E := Real.exp (-Real.sqrt (L / ξ))
  have hL : 0 < L := Real.log_pos hy
  have hξone : 1 ≤ ξ := by dsimp [ξ]; linarith
  have hξsq : 1 ≤ ξ ^ 2 := one_le_pow₀ hξone
  have hE : Real.exp (-Real.sqrt (L / 6)) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL.le (by norm_num) hξ))
  have hcomp : Real.exp (-Real.sqrt (L / 6)) ≤ ξ ^ 2 * E :=
    hE.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hξsq (Real.exp_pos _).le)
  have hscaled := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ D * L ^ 4 by positivity)
  apply (lt_div_iff₀ (pow_pos hL 4)).mpr
  calc
    _ ≤ D * (L ^ 4 * ξ ^ 2 * E) := by convert hscaled using 1 <;> ring
    _ < m := hsmall
    _ ≤ iwaniecAuxG rank 4 := (iwaniecAuxG_bounds rank (by norm_num : (2 : Real) ≤ 4)).1

theorem eventually_iwaniecQ_d2_error_absorbed {D : Real} (hD : 0 ≤ D) :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart rank ≤ s →
      (if Even rank ∧ s < 4 then D * Real.exp (-Real.sqrt (Real.log level / 6)) else 0) ≤
        iwaniecAuxG rank s / Real.log level ^ 4 := by
  filter_upwards [eventually_iwaniec_source_four_three hD] with level hlevel
  refine ⟨hlevel.1, ?_⟩
  intro rank s hs
  by_cases hcase : Even rank ∧ s < 4
  · rw [if_pos hcase]
    exact (hlevel.2 rank).le.trans (div_le_div_of_nonneg_right
      (iwaniecAuxG_antitoneOn_exactDomain rank hs (hs.trans hcase.2.le) hcase.2.le)
      (pow_nonneg (Real.log_pos hlevel.1).le 4))
  · rw [if_neg hcase]
    exact div_nonneg (iwaniecAuxG_pos_exactDomain rank hs).le (pow_nonneg (Real.log_pos hlevel.1).le 4)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecUntruncatedThresholdMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Pure first-cubic-failure mass with no artificial depth parameter. -/
def iwaniecUntruncatedThresholdMass
    {α : Type*} (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) : List α → List α → Real
  | _selected, [] => 0
  | selected, factor :: tail =>
      let skipped := iwaniecUntruncatedThresholdMass evenRestriction
        factorWeight selected tail
      if Even selected.length ∨ evenRestriction selected factor then
        skipped + |factorWeight factor| *
          iwaniecUntruncatedThresholdMass evenRestriction factorWeight
            (selected ++ [factor]) tail
      else
        skipped + |factorWeight factor| *
          |iwaniecListEulerProduct factorWeight tail|

theorem iwaniecUntruncatedThresholdMass_nonneg
    {α : Type*} (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    0 ≤ iwaniecUntruncatedThresholdMass evenRestriction factorWeight
      selected tail := by
  induction tail generalizing selected with
  | nil => simp [iwaniecUntruncatedThresholdMass]
  | cons factor tail ih =>
      rw [iwaniecUntruncatedThresholdMass]
      by_cases hselect : Even selected.length ∨
          evenRestriction selected factor
      · rw [if_pos hselect]
        exact add_nonneg (ih selected)
          (mul_nonneg (abs_nonneg _) (ih (selected ++ [factor])))
      · rw [if_neg hselect]
        exact add_nonneg (ih selected)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Below the finite-pool depth ceiling, threshold mass is exactly the pure
untruncated first-failure recursion. -/
theorem iwaniecCubicThresholdMass_eq_untruncated_of_totalDepth
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α)
    (hdepth : selected.length + tail.length < 2 * r) :
    iwaniecCubicThresholdMass r evenRestriction factorWeight selected tail =
      iwaniecUntruncatedThresholdMass evenRestriction factorWeight
        selected tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecCubicThresholdMass,
        iwaniecUntruncatedThresholdMass]
  | cons factor tail ih =>
      simp only [List.length_cons] at hdepth
      rw [iwaniecCubicThresholdMass,
        iwaniecUntruncatedThresholdMass]
      have hselectionDepth : selected.length + 1 < 2 * r := by omega
      by_cases hchoice : Even selected.length ∨
          evenRestriction selected factor
      · have hselect : selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor) :=
          ⟨hselectionDepth, hchoice⟩
        rw [dif_pos hselect, if_pos hchoice]
        rw [ih selected (by omega)]
        rw [ih (selected ++ [factor]) (by
          simp only [List.length_append, List.length_singleton]
          omega)]
      · have hnotSelect : ¬(selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor)) := by
          intro hselect
          exact hchoice hselect.2
        rw [dif_neg hnotSelect]
        have hnotTerminal : ¬2 * r ≤ selected.length + 1 := by omega
        rw [if_neg hnotTerminal, if_neg hchoice]
        rw [ih selected (by omega)]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanIwaniecStoppedMassReduction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecPrimePoolStoppedMass (r y cutoff : Nat) : Real :=
  iwaniecWeightedStoppedMass r (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight []
    (iwaniecDescendingFactors (vaughanPrimePool cutoff))

def iwaniecPrimePoolTerminalMass (r y cutoff : Nat) : Real :=
  iwaniecCubicTerminalMass r (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight []
    (iwaniecDescendingFactors (vaughanPrimePool cutoff))

def iwaniecPrimePoolThresholdMass (r y cutoff : Nat) : Real :=
  iwaniecCubicThresholdMass r (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight []
    (iwaniecDescendingFactors (vaughanPrimePool cutoff))

def iwaniecPrimePoolUntruncatedRank (cutoff : Nat) : Nat :=
  (vaughanPrimePool cutoff).card + 1

def iwaniecPrimePoolCubicFailureMass (y cutoff : Nat) : Real :=
  iwaniecUntruncatedThresholdMass (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight []
    (iwaniecDescendingFactors (vaughanPrimePool cutoff))

theorem iwaniecPrimePoolUntruncatedRank_pos (cutoff : Nat) :
    0 < iwaniecPrimePoolUntruncatedRank cutoff := by
  unfold iwaniecPrimePoolUntruncatedRank
  omega

theorem iwaniecPrimePoolTerminalMass_untruncated_eq_zero
    (y cutoff : Nat) :
    iwaniecPrimePoolTerminalMass
      (iwaniecPrimePoolUntruncatedRank cutoff) y cutoff = 0 := by
  unfold iwaniecPrimePoolTerminalMass
  apply iwaniecCubicTerminalMass_eq_zero_of_totalDepth
  simp [iwaniecPrimePoolUntruncatedRank, iwaniecDescendingFactors]
  omega

theorem iwaniecPrimePoolThresholdMass_untruncated_eq_cubicFailure
    (y cutoff : Nat) :
    iwaniecPrimePoolThresholdMass
        (iwaniecPrimePoolUntruncatedRank cutoff) y cutoff =
      iwaniecPrimePoolCubicFailureMass y cutoff := by
  unfold iwaniecPrimePoolThresholdMass
    iwaniecPrimePoolCubicFailureMass
  apply iwaniecCubicThresholdMass_eq_untruncated_of_totalDepth
  simp [iwaniecPrimePoolUntruncatedRank, iwaniecDescendingFactors]
  omega

theorem iwaniecPrimePoolStoppedMass_eq_terminal_add_threshold
    (r y cutoff : Nat) :
    iwaniecPrimePoolStoppedMass r y cutoff =
      iwaniecPrimePoolTerminalMass r y cutoff +
        iwaniecPrimePoolThresholdMass r y cutoff := by
  exact iwaniecWeightedStoppedMass_eq_terminal_add_threshold _ _ _ _ _

/-- Final actual-state reduction with every signed quantity removed.  The sole
new analytic object is the nonnegative stopped mass. -/
theorem vaughanIwaniec_stoppedMass_reduction
    {Q : Finset Nat} {cutoff lower length r y : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff)
    (hr : 0 < r) (hy : 1 < y) (hcutoffY : cutoff < y) :
    (length : Real) *
          (Erdos696.Mertens.mertensProd cutoff -
            iwaniecPrimePoolStoppedMass r y cutoff) -
        y - (Q.card * (length / cutoff + 1) : Nat) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have htree := vaughanIwaniec_primePool_mainTree_reduction
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    (r := r) (y := y) hprime hcutoff hr hy hcutoffY
  have htreeLower := euler_sub_stoppedMass_le_iwaniecWeightedTree
    r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight []
    (iwaniecDescendingFactors (vaughanPrimePool cutoff))
  rw [vaughanPrimePool_euler_eq_mertensProd] at htreeLower
  have hlengthNonneg : (0 : Real) ≤ length := by positivity
  have hscaled := mul_le_mul_of_nonneg_left htreeLower hlengthNonneg
  unfold iwaniecPrimePoolStoppedMass
  linarith

theorem iwaniecPrimePoolStoppedMass_nonneg
    (r y cutoff : Nat) :
    0 ≤ iwaniecPrimePoolStoppedMass r y cutoff := by
  unfold iwaniecPrimePoolStoppedMass
  exact iwaniecWeightedStoppedMass_nonneg _ _ _ _ _

/-- Fully split final reduction: terminal depth tail and cubic-threshold tail
are now independent positive analytic targets. -/
theorem vaughanIwaniec_terminal_threshold_reduction
    {Q : Finset Nat} {cutoff lower length r y : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff)
    (hr : 0 < r) (hy : 1 < y) (hcutoffY : cutoff < y) :
    (length : Real) *
          (Erdos696.Mertens.mertensProd cutoff -
            iwaniecPrimePoolTerminalMass r y cutoff -
            iwaniecPrimePoolThresholdMass r y cutoff) -
        y - (Q.card * (length / cutoff + 1) : Nat) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have h := vaughanIwaniec_stoppedMass_reduction
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    (r := r) (y := y) hprime hcutoff hr hy hcutoffY
  rw [iwaniecPrimePoolStoppedMass_eq_terminal_add_threshold] at h
  linarith

/-- With the finite pool's untruncated rank, the sole remaining analytic loss
is the cubic-threshold mass. -/
theorem vaughanIwaniec_thresholdOnly_reduction
    {Q : Finset Nat} {cutoff lower length y : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff)
    (hy : 1 < y) (hcutoffY : cutoff < y) :
    (length : Real) *
          (Erdos696.Mertens.mertensProd cutoff -
            iwaniecPrimePoolThresholdMass
              (iwaniecPrimePoolUntruncatedRank cutoff) y cutoff) -
        y - (Q.card * (length / cutoff + 1) : Nat) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have h := vaughanIwaniec_terminal_threshold_reduction
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    (r := iwaniecPrimePoolUntruncatedRank cutoff) (y := y)
    hprime hcutoff (iwaniecPrimePoolUntruncatedRank_pos cutoff)
    hy hcutoffY
  rw [iwaniecPrimePoolTerminalMass_untruncated_eq_zero] at h
  simpa using h

/-- Canonical final sieve reduction: only the first cubic-failure mass
remains. -/
theorem vaughanIwaniec_cubicFailureOnly_reduction
    {Q : Finset Nat} {cutoff lower length y : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff)
    (hy : 1 < y) (hcutoffY : cutoff < y) :
    (length : Real) *
          (Erdos696.Mertens.mertensProd cutoff -
            iwaniecPrimePoolCubicFailureMass y cutoff) -
        y - (Q.card * (length / cutoff + 1) : Nat) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have h := vaughanIwaniec_thresholdOnly_reduction
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    (y := y) hprime hcutoff hy hcutoffY
  rw [iwaniecPrimePoolThresholdMass_untruncated_eq_cubicFailure] at h
  exact h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimePoolTerminalBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem sum_abs_reciprocal_descendingFactors
    (factors : Finset Nat) :
    ((iwaniecDescendingFactors factors).map fun p =>
        |iwaniecReciprocalFactorWeight p|).sum =
      ∑ p ∈ factors, (p : Real)⁻¹ := by
  let weight := fun p : Nat => |iwaniecReciprocalFactorWeight p|
  have hperm := Finset.sort_perm_toList factors
    (fun left right : Nat => right ≤ left)
  calc
    ((iwaniecDescendingFactors factors).map weight).sum =
        (factors.toList.map weight).sum :=
      List.Perm.sum_eq (hperm.map weight)
    _ = ∑ p ∈ factors, weight p := Finset.sum_map_toList factors weight
    _ = ∑ p ∈ factors, (p : Real)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [weight, iwaniecReciprocalFactorWeight]
      rw [abs_of_nonneg]
      positivity

theorem reciprocalPrime_eulerFactor_abs_le_one
    {p : Nat} (hp : Nat.Prime p) :
    |1 - iwaniecReciprocalFactorWeight p| ≤ 1 := by
  have hinvNonneg : (0 : Real) ≤ (p : Real)⁻¹ := by positivity
  have hinvLe : (p : Real)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  unfold iwaniecReciprocalFactorWeight
  rw [abs_of_nonneg (sub_nonneg.mpr hinvLe)]
  linarith

/-- The terminal `2r` tail is completely controlled by a factorial moment of
the prime reciprocal sum. -/
theorem factorial_mul_iwaniecPrimePoolTerminalMass_le
    (r y cutoff : Nat) (hr : 0 < r) :
    ((2 * r).factorial : Real) *
        iwaniecPrimePoolTerminalMass r y cutoff ≤
      Erdos696.Mertens.primeReciprocalSum cutoff ^ (2 * r) := by
  let factors := iwaniecDescendingFactors (vaughanPrimePool cutoff)
  have hfactor : ∀ p ∈ factors,
      |1 - iwaniecReciprocalFactorWeight p| ≤ 1 := by
    intro p hp
    have hpPool : p ∈ vaughanPrimePool cutoff := by
      simpa [factors, iwaniecDescendingFactors] using hp
    exact reciprocalPrime_eulerFactor_abs_le_one
      (vaughanPrimePool_prime cutoff p hpPool)
  have hterminal := iwaniecCubicTerminalMass_le_elementary
    r (iwaniecCubicEvenRestriction y) iwaniecReciprocalFactorWeight
    [] factors (by simp; omega) hfactor
  have hfactorialNonneg : (0 : Real) ≤ (2 * r).factorial := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hterminal hfactorialNonneg
  have helementary := factorial_mul_iwaniecElementaryMass_le_sum_pow
    iwaniecReciprocalFactorWeight (2 * r) factors
  unfold iwaniecPrimePoolTerminalMass
  change ((2 * r).factorial : Real) *
      iwaniecCubicTerminalMass r (iwaniecCubicEvenRestriction y)
        iwaniecReciprocalFactorWeight [] factors ≤ _
  calc
    ((2 * r).factorial : Real) *
        iwaniecCubicTerminalMass r (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight [] factors ≤
      ((2 * r).factorial : Real) *
        iwaniecElementaryMass iwaniecReciprocalFactorWeight (2 * r) factors :=
      hscaled
    _ ≤ (factors.map fun p => |iwaniecReciprocalFactorWeight p|).sum ^
        (2 * r) := helementary
    _ = (∑ p ∈ vaughanPrimePool cutoff, (p : Real)⁻¹) ^
        (2 * r) := by
      rw [sum_abs_reciprocal_descendingFactors]
    _ = Erdos696.Mertens.primeReciprocalSum cutoff ^ (2 * r) := by
      rw [vaughanPrimePool_reciprocalSum_eq_mertens]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedElementaryBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The actual stopped layer is bounded by the elementary symmetric
mass on the same list. The suffix Euler factor is proved at most one. -/
theorem iwaniecCubicRealThresholdLayer_le_elementary (offset : Nat) (level : Real)
    (factors : List Nat) (k : Nat)
    (hfactor : ∀ p ∈ factors, |1 - iwaniecReciprocalFactorWeight p| ≤ 1) :
    iwaniecCubicRealThresholdLayer offset level factors k ≤
      iwaniecElementaryMass iwaniecReciprocalFactorWeight k factors := by
  induction factors generalizing offset level k with
  | nil => cases k <;> simp [iwaniecElementaryMass]
  | cons p tail ih =>
      have ht : ∀ q ∈ tail, |1 - iwaniecReciprocalFactorWeight q| ≤ 1 := fun q hq => hfactor q (by simp [hq])
      cases k with
      | zero => simp [iwaniecElementaryMass]
      | succ k =>
          have hs := ih offset level (k + 1) ht
          have hchild := ih (offset + 1) (level / p) k ht
          have hp0 : 0 ≤ (p : Real)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
          have hw : |iwaniecReciprocalFactorWeight p| = (p : Real)⁻¹ := by
            unfold iwaniecReciprocalFactorWeight
            exact abs_of_nonneg hp0
          rw [iwaniecCubicRealThresholdLayer, iwaniecElementaryMass, hw]
          by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
          · rw [if_pos hc]
            exact add_le_add hs (mul_le_mul_of_nonneg_left hchild hp0)
          · rw [if_neg hc]
            by_cases hk : k = 0
            · subst k
              simp only [if_true, iwaniecElementaryMass]
              have he := abs_iwaniecListEulerProduct_le_one iwaniecReciprocalFactorWeight tail ht
              exact add_le_add hs (mul_le_mul_of_nonneg_left he hp0)
            · rw [if_neg hk]
              exact add_le_add hs (mul_nonneg hp0 (iwaniecElementaryMass_nonneg _ _ _))

theorem factorial_mul_iwaniecPaperStoppedLayer_le (offset : Nat) (level z : Real) (k : Nat) :
    (k.factorial : Real) * iwaniecPaperStoppedLayer offset level z k ≤
      (∑ p ∈ iwaniecStrictPrimePool z, (p : Real)⁻¹) ^ k := by
  have hf : ∀ p ∈ iwaniecDescendingFactors (iwaniecStrictPrimePool z),
      |1 - iwaniecReciprocalFactorWeight p| ≤ 1 := by
    intro p hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by simpa [iwaniecDescendingFactors] using hp
    exact reciprocalPrime_eulerFactor_abs_le_one (mem_iwaniecStrictPrimePool.mp hpPool).1
  have hh := mul_le_mul_of_nonneg_left
    (iwaniecCubicRealThresholdLayer_le_elementary offset level _ k hf)
    (Nat.cast_nonneg k.factorial : (0 : Real) ≤ k.factorial)
  have hE := factorial_mul_iwaniecElementaryMass_le_sum_pow iwaniecReciprocalFactorWeight k
    (iwaniecDescendingFactors (iwaniecStrictPrimePool z))
  rw [sum_abs_reciprocal_descendingFactors] at hE
  exact hh.trans hE

theorem iwaniecPaperStoppedLayer_le_reciprocal_factorial (offset : Nat) (level z : Real) (k : Nat) :
    iwaniecPaperStoppedLayer offset level z k ≤
      (∑ p ∈ iwaniecStrictPrimePool z, (p : Real)⁻¹) ^ k / (k.factorial : Real) := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0 : Real) < k.factorial)).mpr
  simpa only [mul_comm] using factorial_mul_iwaniecPaperStoppedLayer_le offset level z k

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQFactorialTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperD_le_factorial_term (rank : Nat) {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) :
    iwaniecPaperD rank level s ≤ iwaniecFactorialTerm (iwaniecStrictPrimeReciprocalSum level) rank := by
  let t := if Even rank then s else max 3 s
  let z := Real.exp (Real.log level / t)
  have ht : 1 ≤ t := by dsimp [t]; split; exact hs; exact hs.trans (le_max_right 3 s)
  have hz : z ≤ level := iwaniecPaperCutoff_le_level hy ht
  have hM := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Nat => (p : Real)⁻¹)
    (iwaniecStrictPrimePool_mono hz) (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hM0 : 0 ≤ ∑ p ∈ iwaniecStrictPrimePool z, (p : Real)⁻¹ :=
    Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hp := pow_le_pow_left₀ hM0 hM rank
  have hd := div_le_div_of_nonneg_right hp (Nat.cast_nonneg rank.factorial : (0 : Real) ≤ rank.factorial)
  have hl := iwaniecPaperStoppedLayer_le_reciprocal_factorial (if Even rank then 0 else 1) level z rank
  exact hl.trans hd

/-- Only ranks beyond the proved support cutoff remain. The upper
bound is the source's finite reciprocal-factorial tail on primes p<y. -/
theorem iwaniecPaperQ_le_factorial_tail (rank K : Nat) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) (hK : ((K + 1 : Nat) : Real) ≤ s) :
    iwaniecPaperQ rank level s ≤
      ∑ k ∈ Finset.Ico K (rank + 1), iwaniecFactorialTerm (iwaniecStrictPrimeReciprocalSum level) k := by
  classical
  let f := fun k : Nat => if (Even k ↔ Even rank) then iwaniecPaperD k level s else 0
  have hsub : Finset.Ico K (rank + 1) ⊆ Finset.range (rank + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hsum := Finset.sum_subset (f := f) hsub (by
    intro k hk hknot
    have hupper := Finset.mem_range.mp hk
    have hsmall : k < K := by
      by_contra hn
      exact hknot (Finset.mem_Ico.mpr ⟨by omega, hupper⟩)
    have hkr : (k : Real) + 2 ≤ ((K + 1 : Nat) : Real) := by exact_mod_cast (show k + 2 ≤ K + 1 by omega)
    have hz := iwaniecPaperD_zero_of_parameter k hy (hkr.trans hK)
    simp only [f, hz, ite_self])
  unfold iwaniecPaperQ
  change (∑ k ∈ Finset.range (rank + 1), f k) ≤ _
  rw [← hsum]
  apply Finset.sum_le_sum
  intro k hk
  dsimp only [f]
  split
  · exact iwaniecPaperD_le_factorial_term k hy hs
  · exact iwaniecFactorialTerm_nonneg
      (Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))) k

theorem iwaniecPaperQ_le_twice_factorial (rank K : Nat) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) (hK : ((K + 1 : Nat) : Real) ≤ s)
    (hthreshold : 2 * iwaniecStrictPrimeReciprocalSum level ≤ ((K + 1 : Nat) : Real)) :
    iwaniecPaperQ rank level s ≤ 2 * iwaniecFactorialTerm (iwaniecStrictPrimeReciprocalSum level) K := by
  have hM : 0 ≤ iwaniecStrictPrimeReciprocalSum level :=
    Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  exact (iwaniecPaperQ_le_factorial_tail rank K hy hs hK).trans
    (iwaniecFactorialTerm_sum_tail_le hM K (rank + 1) hthreshold)

theorem iwaniecPaperQ_le_stirling_tail (rank K : Nat) (hKpos : 0 < K) {level s : Real}
    (hy : 1 < level) (hs : 1 ≤ s) (hK : ((K + 1 : Nat) : Real) ≤ s)
    (hthreshold : 2 * iwaniecStrictPrimeReciprocalSum level ≤ ((K + 1 : Nat) : Real)) :
    iwaniecPaperQ rank level s ≤
      2 * (Real.exp 1 * iwaniecStrictPrimeReciprocalSum level / (K : Real)) ^ K := by
  have hM : 0 ≤ iwaniecStrictPrimeReciprocalSum level :=
    Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  exact (iwaniecPaperQ_le_twice_factorial rank K hy hs hK hthreshold).trans
    (mul_le_mul_of_nonneg_left (iwaniecFactorialTerm_le_stirling_power hM K hKpos) (by norm_num))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQFarFactorial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


/-- The first integer k satisfying k>xi-3 in the source far tail. -/
def iwaniecQFarDepth (xi : Real) : Nat := Nat.floor xi - 2

theorem iwaniecQFarDepth_bounds {xi : Real} (hxi : 4 ≤ xi) :
    0 < iwaniecQFarDepth xi ∧ xi - 3 < (iwaniecQFarDepth xi : Real) ∧
      ((iwaniecQFarDepth xi + 1 : Nat) : Real) ≤ xi - 1 ∧
      xi - 2 ≤ ((iwaniecQFarDepth xi + 1 : Nat) : Real) := by
  have hfloor4 : 4 ≤ Nat.floor xi := Nat.le_floor hxi
  have hlo := Nat.floor_le (show 0 ≤ xi by linarith)
  have hhi := Nat.lt_floor_add_one xi
  have hcast : (iwaniecQFarDepth xi : Real) = (Nat.floor xi : Real) - 2 := by
    unfold iwaniecQFarDepth
    rw [Nat.cast_sub (by omega : 2 ≤ Nat.floor xi), Nat.cast_ofNat]
  have hsucc : ((iwaniecQFarDepth xi + 1 : Nat) : Real) = (Nat.floor xi : Real) - 1 := by
    rw [Nat.cast_add, Nat.cast_one, hcast]
    ring
  refine ⟨by unfold iwaniecQFarDepth; omega, ?_, ?_, ?_⟩
  · rw [hcast]
    linarith
  · rw [hsucc]
    linarith
  · rw [hsucc]
    linarith

theorem iwaniecQFarDepth_le_iff {xi : Real} (hxi : 4 ≤ xi) (k : Nat) :
    iwaniecQFarDepth xi ≤ k ↔ xi - 3 < (k : Real) := by
  have hdata := iwaniecQFarDepth_bounds hxi
  constructor
  · intro hk
    exact hdata.2.1.trans_le (by exact_mod_cast hk)
  · intro hk
    have hf := Nat.floor_le (show 0 ≤ xi by linarith)
    have hfr : (Nat.floor xi : Real) < (k : Real) + 3 := by linarith
    have hfn : Nat.floor xi < k + 3 := by exact_mod_cast hfr
    unfold iwaniecQFarDepth
    omega

/-- The actual Q far point after the source reciprocal-factorial
estimate and Stirling. The rounded lower degree is kept explicit. -/
theorem eventually_iwaniecPaperQ_far_factorial_bound :
    ∀ᶠ level : Real in atTop, 1 < level ∧ 4 ≤ iwaniecPaperXi level ∧ ∀ rank : Nat,
      iwaniecPaperQ rank level (iwaniecPaperXi level - 1) ≤
        2 * (3 * Real.log (Real.log level) / (iwaniecQFarDepth (iwaniecPaperXi level) : Real)) ^
          iwaniecQFarDepth (iwaniecPaperXi level) := by
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop 4,
    tendsto_iwaniecLogLog_atTop.eventually_ge_atTop 1,
    tendsto_iwaniecPaperXi_div_loglog_atTop.eventually_ge_atTop 8,
    eventually_iwaniecExp_mul_primeReciprocal_le_three_loglog]
    with level hy hxi ht hratio hM
  refine ⟨hy, hxi, ?_⟩
  intro rank
  let xi := iwaniecPaperXi level
  let K := iwaniecQFarDepth xi
  let T := Real.log (Real.log level)
  let M := iwaniecStrictPrimeReciprocalSum level
  have hT : 0 < T := by dsimp [T]; linarith
  have hxiT : 8 * T ≤ xi := (le_div_iff₀ hT).mp hratio
  have hdepth := iwaniecQFarDepth_bounds hxi
  have hK : 0 < K := hdepth.1
  have hK0 : (0 : Real) < K := by exact_mod_cast hK
  have hKhigh : ((K + 1 : Nat) : Real) ≤ xi - 1 := hdepth.2.2.1
  have hKlow : xi - 2 ≤ ((K + 1 : Nat) : Real) := hdepth.2.2.2
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  have heM : Real.exp 1 * M ≤ 3 * T := hM level le_rfl
  have hMle : M ≤ 3 * T := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    have hh := mul_le_mul_of_nonneg_right he hM0
    nlinarith only [hh, heM]
  have hthreshold : 2 * M ≤ ((K + 1 : Nat) : Real) := by
    change 1 ≤ T at ht
    linarith
  have htail := iwaniecPaperQ_le_stirling_tail rank K hK hy (show 1 ≤ xi - 1 by dsimp [xi]; linarith)
    hKhigh hthreshold
  have hbase := div_le_div_of_nonneg_right heM hK0.le
  have hp := pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos _).le hM0) hK0.le) hbase K
  exact htail.trans (mul_le_mul_of_nonneg_left hp (by norm_num))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQFarRoundingScalar -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniecQFar_rounding_margin :
    ∀ᶠ xi : Real in atTop, 15 ≤ xi ∧
      3 * Real.log xi + Real.log 2 < xi * Real.log (4 / 3 : Real) := by
  let c := Real.log (4 / 3 : Real)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hlim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (max 15 (2 * Real.log 2 / c)),
    hlim.eventually (Iio_mem_nhds (show (0 : Real) < c / 6 by positivity))] with xi hxi hlog
  have hxi15 : 15 ≤ xi := (le_max_left _ _).trans hxi
  have hxi0 : 0 < xi := by linarith
  have hconst : 2 * Real.log 2 ≤ xi * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hxi)
  have hscaled := (div_lt_iff₀ hxi0).mp (show Real.log xi / xi < c / 6 from hlog)
  refine ⟨hxi15, ?_⟩
  change 3 * Real.log xi + Real.log 2 < xi * c
  nlinarith only [hconst, hscaled]

/-- The source's literal fixedValue-5 power bound, with the first
integer degree K and all of its rounding cost explicitly accounted for. -/
theorem iwaniecQFar_rounded_power_lt {xi T : Real} {K : Nat}
    (hxi : 15 ≤ xi) (hmargin : 3 * Real.log xi + Real.log 2 < xi * Real.log (4 / 3 : Real))
    (hT : 1 ≤ T) (hsmall : 5 * T < xi) (hK : xi - 3 ≤ (K : Real)) :
    2 * (3 * T / (K : Real)) ^ K < (5 * T / xi) ^ xi := by
  have hxi0 : 0 < xi := by linarith
  have hT0 : 0 < T := by linarith
  have hK0 : (0 : Real) < K := by linarith
  have hKfour : (4 / 5 : Real) * xi ≤ (K : Real) := by linarith
  let A := 5 * T / xi
  let B := (15 / 4 : Real) * T / xi
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hbase0 : 0 < 3 * T / (K : Real) := by positivity
  have hbase : 3 * T / (K : Real) ≤ B := by
    apply (div_le_div_iff₀ hK0 hxi0).mpr
    have hh := mul_le_mul_of_nonneg_left hKfour (show 0 ≤ (15 / 4 : Real) * T by positivity)
    nlinarith only [hh]
  have hB1 : B < 1 := (div_lt_one₀ hxi0).mpr (by nlinarith only [hsmall, hT0])
  have hlogB0 : Real.log B ≤ 0 := Real.log_nonpos hB0.le hB1.le
  have hNum : 1 ≤ (15 / 4 : Real) * T := by linarith
  have hlogB : Real.log B = Real.log ((15 / 4 : Real) * T) - Real.log xi :=
    Real.log_div (by positivity) hxi0.ne'
  have hlogBlo : -Real.log xi ≤ Real.log B := by
    rw [hlogB]
    have hh := Real.log_nonneg hNum
    linarith
  have hAB : A = B * (4 / 3 : Real) := by dsimp [A, B]; ring
  have hlogA : Real.log A = Real.log B + Real.log (4 / 3 : Real) := by
    rw [hAB, Real.log_mul hB0.ne' (by norm_num)]
  have hlogFinal : Real.log 2 + (xi - 3) * Real.log B < xi * Real.log A := by
    rw [hlogA]
    nlinarith only [hmargin, hlogBlo]
  calc
    2 * (3 * T / (K : Real)) ^ K = Real.exp (Real.log 2 + (K : Real) * Real.log (3 * T / (K : Real))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : Real) < 2), Real.exp_nat_mul, Real.exp_log hbase0]
    _ ≤ Real.exp (Real.log 2 + (K : Real) * Real.log B) := by
      apply Real.exp_le_exp.mpr
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hbase0 hbase) hK0.le)
    _ ≤ Real.exp (Real.log 2 + (xi - 3) * Real.log B) := by
      apply Real.exp_le_exp.mpr
      exact add_le_add le_rfl (mul_le_mul_of_nonpos_right hK hlogB0)
    _ < Real.exp (xi * Real.log A) := Real.exp_lt_exp.mpr hlogFinal
    _ = (5 * T / xi) ^ xi := by
      change Real.exp (xi * Real.log A) = A ^ xi
      rw [Real.rpow_def_of_pos hA0]
      congr 1
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperASharpSplit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


/-- A short layer has index at most `degree`, not `degree+1`.  Keeping this
endpoint is essential when the real splitting point is rounded upward. -/
theorem iwaniecCubicRealProductCount_sum_short_le_degree
    (offset : Nat) (level : Real) (factors : List Nat) (upper degree : Nat)
    {z : Real} (hz : 1 ≤ z) (hsize : (factors.length : Real) ≤ z)
    (hupper : upper ≤ degree + 1) :
    (∑ k ∈ Finset.range upper,
      (iwaniecCubicRealProductCount offset level factors k : Real)) ≤ 3 * z ^ degree := by
  have hterm : ∀ k ∈ Finset.range upper,
      (iwaniecCubicRealProductCount offset level factors k : Real) ≤
        z ^ degree * (1 / (k.factorial : Real)) := by
    intro k hk
    have hcount : (iwaniecCubicRealProductCount offset level factors k : Real) ≤
        factors.length.choose k := by
      exact_mod_cast iwaniecCubicRealProductCount_le_choose offset level factors k
    have hchoose := Nat.choose_le_pow_div (α := Real) k factors.length
    have hpower : (factors.length : Real) ^ k ≤ z ^ degree := by
      exact (pow_le_pow_left₀ (by positivity) hsize k).trans
        (pow_le_pow_right₀ hz (by have := Finset.mem_range.mp hk; omega))
    have hdiv := div_le_div_of_nonneg_right hpower
      (by positivity : (0 : Real) ≤ k.factorial)
    exact (hcount.trans hchoose).trans (by simpa [div_eq_mul_inv] using hdiv)
  have hexp : (∑ k ∈ Finset.range upper, (1 : Real) / k.factorial) ≤ Real.exp 1 := by
    simpa using Real.sum_le_exp_of_nonneg (x := (1 : Real)) (by norm_num) upper
  calc
    (∑ k ∈ Finset.range upper,
        (iwaniecCubicRealProductCount offset level factors k : Real)) ≤
        ∑ k ∈ Finset.range upper, z ^ degree * (1 / (k.factorial : Real)) :=
      Finset.sum_le_sum hterm
    _ = z ^ degree * ∑ k ∈ Finset.range upper, (1 : Real) / k.factorial := by
      rw [Finset.mul_sum]
    _ ≤ z ^ degree * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hexp (pow_nonneg (by linarith) _)
    _ ≤ z ^ degree * 3 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (pow_nonneg (by linarith) _)
    _ = 3 * z ^ degree := by ring

theorem iwaniecPaperSupportCount_sharp_short_long_bound
    (rank K : Nat) (hKPos : 0 < K) {level z : Real}
    (hlevel : 0 ≤ level) (hz : 1 ≤ z)
    (hthreshold : 2 * iwaniecStrictPrimeReciprocalSum z ≤ (K + 1 : Nat)) :
    (iwaniecPaperSupportCount rank level z : Real) ≤
      3 * z ^ (K - 1) +
        2 * level * (iwaniecStrictPrimeReciprocalSum z) ^ K / K.factorial := by
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  let offset := if Even rank then 1 else 0
  have hsize : (factors.length : Real) ≤ z := by
    simpa [factors, iwaniecDescendingFactors] using
      iwaniecStrictPrimePool_card_le (by linarith : 0 ≤ z)
  have hpos : ∀ p ∈ factors, 0 < p := by
    apply iwaniecDescendingFactors_positive
    intro p hp
    exact (mem_iwaniecStrictPrimePool.mp hp).1
  have hrecip : (factors.map (fun p : Nat => (p : Real)⁻¹)).sum =
      iwaniecStrictPrimeReciprocalSum z := iwaniecStrictPrimeReciprocalSum_eq_list z
  have hnonneg : 0 ≤ iwaniecStrictPrimeReciprocalSum z := by
    unfold iwaniecStrictPrimeReciprocalSum
    exact Finset.sum_nonneg (fun p _hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  unfold iwaniecPaperSupportCount
  rw [Nat.cast_sum]
  change (∑ k ∈ Finset.range (rank + 1),
    (iwaniecCubicRealProductCount offset level factors k : Real)) ≤ _
  by_cases hK : K ≤ rank + 1
  · have hshort := iwaniecCubicRealProductCount_sum_short_le_degree
      offset level factors K (K - 1) hz hsize (by omega)
    have hlong := iwaniecCubicRealProductCount_sum_tail_le
      offset level factors K (rank + 1) hlevel hpos (by rwa [hrecip])
    rw [hrecip] at hlong
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun k => (iwaniecCubicRealProductCount offset level factors k : Real)) hK
    rw [← hsplit]
    exact add_le_add hshort hlong
  · have hshort := iwaniecCubicRealProductCount_sum_short_le_degree
      offset level factors (rank + 1) (K - 1) hz hsize (by omega)
    have htailNonneg : 0 ≤
        2 * level * (iwaniecStrictPrimeReciprocalSum z) ^ K / K.factorial := by positivity
    exact hshort.trans (le_add_of_nonneg_right htailNonneg)

theorem eventually_iwaniecPaperA_sharp_stirling_bound :
    ∀ᶠ level : Real in atTop, ∀ rank K : Nat, ∀ s : Real,
      0 < K → 1 ≤ s → 6 * Real.log (Real.log level) ≤ (K + 1 : Nat) →
      (iwaniecPaperA rank level s : Real) ≤
        3 * Real.exp (((K - 1 : Nat) : Real) * Real.log level / s) +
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
  have hcount := iwaniecPaperSupportCount_sharp_short_long_bound rank K hK
    (zero_le_one.trans hlevel.le) hzOne (by change 2 * M ≤ (K + 1 : Nat); linarith)
  have htail := iwaniecFactorialTerm_le_stirling_power hMNonneg K hK
  have hKPos : (0 : Real) < K := by exact_mod_cast hK
  have hbase := div_le_div_of_nonneg_right heM hKPos.le
  have hbaseNonneg : 0 ≤ Real.exp 1 * M / K := by positivity
  have hscaled := mul_le_mul_of_nonneg_left
    (htail.trans (pow_le_pow_left₀ hbaseNonneg hbase K))
    (by positivity : (0 : Real) ≤ 2 * level)
  have hzPower : z ^ (K - 1) =
      Real.exp (((K - 1 : Nat) : Real) * Real.log level / s) := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hzPower] at hcount
  change (iwaniecPaperA rank level s : Real) ≤
    3 * Real.exp (((K - 1 : Nat) : Real) * Real.log level / s) +
      2 * level * M ^ K / K.factorial at hcount
  unfold iwaniecFactorialTerm at hscaled
  have htailScaled : 2 * level * M ^ K / K.factorial ≤
      2 * level * (3 * Real.log (Real.log level) / K) ^ K := by
    simpa only [mul_div_assoc] using hscaled
  exact hcount.trans (add_le_add le_rfl htailScaled)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiRoundedBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecReciprocalPower_antitone
    {B a b : Real} (hB : 0 < B) (ha : 0 < a) (hBa : B ≤ a) (hab : a ≤ b) :
    (B / b) ^ b ≤ (B / a) ^ a := by
  have hb : 0 < b := ha.trans_le hab
  have hbase : B / b ≤ B / a := div_le_div_of_nonneg_left hB.le ha hab
  calc
    (B / b) ^ b ≤ (B / a) ^ b :=
      Real.rpow_le_rpow (div_nonneg hB.le hb.le) hbase hb.le
    _ ≤ (B / a) ^ a := Real.rpow_le_rpow_of_exponent_ge
      (div_pos hB ha) ((div_le_one ha).2 hBa) hab

theorem iwaniecXiSplitThreshold_long_power_le
    {xi B : Real} (hxi : 1 < xi) (hlog : 1 < Real.log xi)
    (hB : 0 < B) (hBsplit : B ≤ iwaniecXiSplit xi) :
    (B / (iwaniecXiSplitThreshold xi : Real)) ^ iwaniecXiSplitThreshold xi ≤
      (B / iwaniecXiSplit xi) ^ iwaniecXiSplit xi := by
  have h := iwaniecReciprocalPower_antitone hB (iwaniecXiSplit_pos hxi hlog)
    hBsplit (iwaniecXiSplit_le_threshold xi)
  simpa only [Real.rpow_natCast] using h

theorem iwaniecXiSplitThreshold_short_exp_le
    {xi level : Real} (hxi : 1 < xi) (hlog : 1 < Real.log xi)
    (hslack : Real.log xi ^ 2 ≤ xi * Real.log 2) (hlevel : 1 < level) :
    Real.exp (((iwaniecXiSplitThreshold xi - 1 : Nat) : Real) *
        Real.log level / (xi - 1)) ≤
      level * Real.exp (-Real.log level / Real.log (2 * xi)) := by
  have hratio := iwaniecXiSplitThreshold_pred_ratio_bound hxi hlog hslack
  have hscaled := mul_le_mul_of_nonneg_right hratio (Real.log_pos hlevel).le
  have hexponent : ((iwaniecXiSplitThreshold xi - 1 : Nat) : Real) *
      Real.log level / (xi - 1) ≤
      (1 - 1 / Real.log (2 * xi)) * Real.log level := by
    convert hscaled using 1 <;> ring
  have hexp := Real.exp_le_exp.mpr hexponent
  have hrewrite : (1 - 1 / Real.log (2 * xi)) * Real.log level =
      Real.log level + (-Real.log level / Real.log (2 * xi)) := by ring
  rwa [hrewrite, Real.exp_add, Real.exp_log (zero_lt_one.trans hlevel)] at hexp

/-- The integer threshold has been fully eliminated from the estimate by
its exact ceiling transport; `xi_1` is the source's real split parameter. -/
theorem eventually_iwaniecPaperA_rounded_xi_bound :
    ∀ᶠ level : Real in atTop, ∀ rank : Nat, ∀ xi : Real,
      2 < xi → 1 < Real.log xi → Real.log xi ^ 2 ≤ xi * Real.log 2 →
      0 < Real.log (Real.log level) →
      6 * Real.log (Real.log level) ≤ iwaniecXiSplit xi →
      (iwaniecPaperA rank level (xi - 1) : Real) ≤
        3 * level * Real.exp (-Real.log level / Real.log (2 * xi)) +
          2 * level *
            (3 * Real.log (Real.log level) / iwaniecXiSplit xi) ^ iwaniecXiSplit xi := by
  filter_upwards [eventually_iwaniecPaperA_sharp_stirling_bound,
    eventually_gt_atTop (1 : Real)] with level hbound hlevel
  intro rank xi hxi hlog hslack hll hsplit
  have hxiOne : 1 < xi := by linarith
  have hK := iwaniecXiSplitThreshold_pos hxiOne hlog
  have hKthreshold : 6 * Real.log (Real.log level) ≤
      (iwaniecXiSplitThreshold xi + 1 : Nat) := by
    have hreal := hsplit.trans (iwaniecXiSplit_le_threshold xi)
    push_cast
    linarith
  have hraw := hbound rank (iwaniecXiSplitThreshold xi) (xi - 1) hK
    (by linarith) hKthreshold
  have hshort := iwaniecXiSplitThreshold_short_exp_le hxiOne hlog hslack hlevel
  have hlong := iwaniecXiSplitThreshold_long_power_le hxiOne hlog
    (show 0 < 3 * Real.log (Real.log level) by positivity)
    (show 3 * Real.log (Real.log level) ≤ iwaniecXiSplit xi by linarith)
  have hshortScaled := mul_le_mul_of_nonneg_left hshort (show (0 : Real) ≤ 3 by norm_num)
  have hlongScaled := mul_le_mul_of_nonneg_left hlong
    (show (0 : Real) ≤ 2 * level by positivity)
  apply hraw.trans
  convert add_le_add hshortScaled hlongScaled using 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAXiPoint -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter

def iwaniecXiShortMajorant (level : Real) : Real :=
  3 * level * Real.exp (-Real.log level / Real.log (2 * iwaniecPaperXi level))

def iwaniecXiLongMajorant (level : Real) : Real :=
  2 * level *
    (3 * Real.log (Real.log level) / iwaniecXiSplit (iwaniecPaperXi level)) ^
      iwaniecXiSplit (iwaniecPaperXi level)

/-- The actual paper far point, uniformly in every rank.  All growth and
rounding hypotheses of the two estimates have now been discharged. -/
theorem eventually_iwaniecPaperA_at_xi_sub_one :
    ∀ᶠ level : Real in atTop, ∀ rank : Nat,
      (iwaniecPaperA rank level (iwaniecPaperXi level - 1) : Real) ≤
        iwaniecXiShortMajorant level + iwaniecXiLongMajorant level := by
  have hslack := tendsto_iwaniecPaperXi_atTop.eventually
    eventually_iwaniecXiSplit_slack
  filter_upwards [eventually_iwaniecPaperA_rounded_xi_bound, hslack,
    tendsto_iwaniecLogLog_atTop.eventually (eventually_gt_atTop (0 : Real)),
    eventually_iwaniecPaperXiSplit_ge_six_loglog]
    with level hbound hxi hloglog hsplit
  intro rank
  exact hbound rank (iwaniecPaperXi level) hxi.1 hxi.2.1 hxi.2.2 hloglog hsplit

end

end Erdos1212Kernel
end
