import Erdos1212Kernel.Part001
import Erdos1212Kernel.Part006
import Erdos1212Kernel.Part011
import Erdos1212Kernel.Part025
import Erdos1212Kernel.Part026
import Erdos1212Kernel.Part027
import Erdos1212Kernel.Part028
import Erdos1212Kernel.Part029
import Erdos1212Kernel.Part064

/- Erdos1212Kernel.IwaniecPaperQRankSaturation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


/-- The source large-rank branch, including both vanishing layers.
The shifted factorial estimate keeps the actual shorter prefix indices. -/
theorem eventually_iwaniecPaperQ_large_rank_saturated :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (rank : Nat) (s : Real), 1 ≤ s →
      2 * Real.log level / Real.log (Real.log level) ≤ ((rank + 2 : Nat) : Real) →
      iwaniecPaperQ (rank + 2) level s = iwaniecPaperQ rank level s ∧
        iwaniecPaperD (rank + 2) level s = 0 ∧ iwaniecPaperD rank level s = 0 := by
  filter_upwards [eventually_iwaniecFactorial_shifted_dominates_level] with level hdata
  obtain ⟨hy, hfac⟩ := hdata
  refine ⟨hy, ?_⟩
  intro rank s hs hr
  have hupper : ((rank + 2 : Nat) : Real) ≤ ((rank + 1 + 3 : Nat) : Real) := by
    exact_mod_cast (show rank + 2 ≤ rank + 1 + 3 by omega)
  have hfactorial := hfac (rank + 1) (hr.trans hupper)
  refine ⟨iwaniecPaperQ_add_two_factorial_saturated rank hy hs hfactorial,
    iwaniecPaperD_add_two_zero_of_factorial rank hy hs hfactorial, ?_⟩
  by_cases hr2 : 2 ≤ rank
  · have hindex : rank - 1 + 3 = rank + 2 := by omega
    have hsmallFac := hfac (rank - 1) (by simpa only [hindex] using hr)
    have hprefix : rank - 2 + 1 = rank - 1 := by omega
    have hzero := iwaniecPaperD_add_two_zero_of_factorial (rank - 2) hy hs
      (by simpa only [hprefix] using hsmallFac)
    simpa only [show rank - 2 + 2 = rank by omega] using hzero
  · have hcases : rank = 0 ∨ rank = 1 := by omega
    rcases hcases with rfl | rfl
    · exact iwaniecPaperD_zero level s
    · exact iwaniecPaperD_one hy s

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperASaturatedStep -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniec_rank_ratio_mono {m n : Nat} (hmn : m ≤ n) :
    (m : Real) / ((m : Real) + 1) ≤ (n : Real) / ((n : Real) + 1) := by
  apply (div_le_div_iff₀ (by positivity : 0 < (m : Real) + 1) (by positivity : 0 < (n : Real) + 1)).mpr
  have hh : (m : Real) ≤ n := by exact_mod_cast hmn
  nlinarith only [hh]

theorem iwaniecPaperAMajorant_add_two {C level s : Real} (hC : 0 ≤ C) (hy : 1 < level)
    (rank : Nat) (hs : iwaniecAuxGStart (rank + 1) ≤ s) :
    iwaniecPaperAMajorant C rank level s ≤ iwaniecPaperAMajorant C (rank + 2) level s := by
  have hstart1 : 1 ≤ iwaniecAuxGStart (rank + 1) := by unfold iwaniecAuxGStart; split_ifs <;> norm_num
  have hW := (iwaniecAuxWeightPower_pos level (hstart1.trans hs)).le
  have hG := (iwaniecAuxG_pos_exactDomain (rank + 1) hs).le
  have hratio := iwaniec_rank_ratio_mono (show rank ≤ rank + 2 by omega)
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hC) hW) hG)
    (sq_nonneg (Real.log level))) (show 0 ≤ level by linarith)
  unfold iwaniecPaperAMajorant
  rw [show rank + 2 + 1 = (rank + 1) + 2 by omega, iwaniecAuxG_add_two]
  exact hh

theorem iwaniecPaperA_saturated_step_bound {C level s : Real}
    (hC : 0 ≤ C) (hy : 1 < level) (rank : Nat)
    (hs : iwaniecAuxGStart (rank + 1) ≤ s)
    (hfactorial : level ≤ ((rank + 2).factorial : Real))
    (hIH : (iwaniecPaperA rank level s : Real) ≤ iwaniecPaperAMajorant C rank level s) :
    (iwaniecPaperA (rank + 2) level s : Real) ≤ iwaniecPaperAMajorant C (rank + 2) level s := by
  rw [iwaniecPaperA_rank_add_two_saturated rank level s hfactorial]
  exact hIH.trans (iwaniecPaperAMajorant_add_two hC hy rank hs)

theorem eventually_iwaniecPaperA_saturated_step :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (C : Real) (rank : Nat) (s : Real), 0 ≤ C →
      iwaniecAuxGStart (rank + 1) ≤ s →
      2 * Real.log level / Real.log (Real.log level) ≤ ((rank + 2 : Nat) : Real) →
      (iwaniecPaperA rank level s : Real) ≤ iwaniecPaperAMajorant C rank level s →
      (iwaniecPaperA (rank + 2) level s : Real) ≤ iwaniecPaperAMajorant C (rank + 2) level s := by
  filter_upwards [eventually_gt_atTop (1 : Real), eventually_iwaniecFactorial_dominates_level] with level hy hfac
  refine ⟨hy, ?_⟩
  intro C rank s hC hs hrank hIH
  exact iwaniecPaperA_saturated_step_bound hC hy rank hs (hfac (rank + 2) hrank) hIH

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQSaturatedStep -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecParitySieveProfile_add_two (rank : Nat) (s : Real) :
    iwaniecParitySieveProfile (rank + 2) s = iwaniecParitySieveProfile rank s := by
  simp only [iwaniecParitySieveProfile, Nat.even_add, even_two, iff_true]

theorem iwaniecPaperQMajorant_add_two {C level s : Real} (hC : 0 ≤ C)
    (rank : Nat) (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecPaperQMajorant C rank level s ≤ iwaniecPaperQMajorant C (rank + 2) level s := by
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hW := (iwaniecAuxWeightPower_pos level (hstart.trans hs)).le
  have hG := (iwaniecAuxG_pos_exactDomain rank hs).le
  have hratio := iwaniec_rank_ratio_mono (show rank ≤ rank + 2 by omega)
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hratio hC) hW) hG) (sq_nonneg (Real.log level))
  unfold iwaniecPaperQMajorant
  rw [iwaniecParitySieveProfile_add_two, iwaniecAuxG_add_two]
  exact add_le_add le_rfl hh

/-- The actual large-rank Q induction step. Saturation keeps parity,
so both the full main profile and G are unchanged; only r/(r+1) grows. -/
theorem eventually_iwaniecPaperQ_saturated_step :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (C : Real) (rank : Nat) (s : Real), 0 ≤ C →
      iwaniecAuxGStart rank ≤ s →
      2 * Real.log level / Real.log (Real.log level) ≤ ((rank + 2 : Nat) : Real) →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank level s <
        iwaniecPaperQMajorant C rank level s →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ (rank + 2) level s <
        iwaniecPaperQMajorant C (rank + 2) level s := by
  filter_upwards [eventually_iwaniecPaperQ_large_rank_saturated] with level hsat
  refine ⟨hsat.1, ?_⟩
  intro C rank s hC hs hrank hIH
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  rw [(hsat.2 rank s (hstart.trans hs) hrank).1]
  exact hIH.trans_le (iwaniecPaperQMajorant_add_two hC rank hs)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQUniformBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- Uniform Theorem 4 bound on the actual finite parity sums Q.
The absolute fixedValue is chosen before rank, level, and parameter.
The extra rank-one case is the proved zero padding, not a premise. -/
theorem exists_iwaniecPaperQ_uniform_bound :
    ∃ C : Real, 0 < C ∧ ∀ rank : Nat, 1 ≤ rank → ∀ level s : Real,
      1 < level → iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi level →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank level s <
        iwaniecPaperQMajorant C rank level s := by
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    (eventually_iwaniecPaperQ_middle_step.and
      (eventually_iwaniecPaperQ_saturated_step.and
        (eventually_iwaniecPaperQ_two_base.and (Real.tendsto_log_atTop.eventually_gt_atTop 1))))
  let Y := max Y₀ (Real.exp 64)
  let CY := (1 + Real.log Y) ^ 3 / iwaniecAuxM (2 * Real.log Y)
  let C := max 2 CY
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCY : CY ≤ C := le_max_right _ _
  have hC : 0 < C := by linarith only [hC2]
  have hlogY : 64 ≤ Real.log Y := by
    have hh := Real.log_le_log (Real.exp_pos (64 : Real)) (le_max_right Y₀ (Real.exp 64))
    simpa only [Real.log_exp] using hh
  refine ⟨C, hC, ?_⟩
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
      intro hr level s hy hs hsξ
      by_cases hrone : rank = 1
      · subst rank
        exact iwaniecPaperQ_one_bound hC hy hs
      · have hr2 : 2 ≤ rank := by omega
        by_cases hyY : level ≤ Y
        · exact iwaniecPaperQ_bounded_level_bound hlogY hCY hr hy hyY hs
        · have hYlevel : Y₀ ≤ level := (le_max_left _ _).trans (le_of_not_ge hyY)
          obtain ⟨hmid, hsat, hbase, _hL⟩ := hY₀ level hYlevel
          by_cases hrtwo : rank = 2
          · subst rank
            have hs2 : 2 ≤ s := by simpa only [iwaniecAuxGStart, even_two, if_true] using hs
            exact hbase.2 C s hC2 hs2
          · have hr3 : 3 ≤ rank := by omega
            by_cases hlarge : 2 * Real.log level / Real.log (Real.log level) ≤ (rank : Real)
            · let k := rank - 2
              have hk : 1 ≤ k := by dsimp [k]; omega
              have hkr : k < rank := by dsimp [k]; omega
              have heq : rank = k + 2 := by dsimp [k]; omega
              have hstart : iwaniecAuxGStart k ≤ s := by
                have hh := hs
                rw [heq, iwaniecAuxGStart_add_two] at hh
                exact hh
              have hIH := ih k hkr hk level s hy hstart hsξ
              have hh := hsat.2 C k s hC.le hstart (by simpa only [← heq] using hlarge) hIH
              simpa only [← heq] using hh
            · let n := rank - 1
              have hn : 1 ≤ n := by dsimp [n]; omega
              have hnr : n < rank := by dsimp [n]; omega
              have heq : rank = n + 1 := by dsimp [n]; omega
              have hstart : iwaniecAuxGStart (n + 1) ≤ s := by simpa only [← heq] using hs
              have hRange : (n : Real) + 1 ≤ 2 * Real.log level / Real.log (Real.log level) := by
                have hh := (lt_of_not_ge hlarge).le
                have hcast : (rank : Real) = (n : Real) + 1 := by exact_mod_cast heq
                rwa [hcast] at hh
              have hIH : ∀ y t : Real, 1 < y → iwaniecAuxGStart n ≤ t → t ≤ iwaniecPaperXi y →
                  Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ n y t < iwaniecPaperQMajorant C n y t := by
                intro y t hy ht htξ
                exact ih n hnr hn y t hy ht htξ
              have hh := hmid.2 C n s hC2 hn hstart hsξ hRange hIH
              simpa only [← heq] using hh

/-- Iwaniec 1971, displayed Theorem 4 (4.1), on its literal rank and
parity domains, with no unproved literature output or induction premise. -/
theorem exists_iwaniecTheorem4_constant :
    ∃ C : Real, 0 < C ∧ ∀ rank : Nat, 2 ≤ rank → ∀ level s : Real,
      1 < level → iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi level →
      Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank level s <
        iwaniecParitySieveProfile rank s / Real.log level +
          C * ((rank : Real) / ((rank : Real) + 1)) * iwaniecAuxWeightPower level s *
            iwaniecAuxG rank s / Real.log level ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_iwaniecPaperQ_uniform_bound
  exact ⟨C, hC, fun rank hr level s hy hs hsξ => hbound rank (by omega) level s hy hs hsξ⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecFiniteMainBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_iwaniecPaperR_cutoff_lower :
    ∃ D : Real, 0 < D ∧ ∀ level s : Real, 1 < level → 0 < s →
      2 ≤ Real.exp (Real.log level / s) →
      s / Real.log level - D * Real.exp (-Real.sqrt (Real.log level / s)) ≤
        Real.exp Real.eulerMascheroniConstant * iwaniecPaperR (Real.exp (Real.log level / s)) := by
  obtain ⟨K, hK, hR⟩ := exists_iwaniecPaperR_unit_error
  let D := Real.exp Real.eulerMascheroniConstant * K
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro level s hy hs hcut
  have hL := Real.log_pos hy
  have herr := hR (Real.exp (Real.log level / s)) hcut
  rw [Real.log_exp] at herr
  have hlower : Real.exp (-Real.eulerMascheroniConstant) / (Real.log level / s) -
      K * Real.exp (-Real.sqrt (Real.log level / s)) ≤ iwaniecPaperR (Real.exp (Real.log level / s)) := by
    have hh := (abs_le.mp herr).1
    linarith only [hh]
  have hcancel : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add]
    simp
  have hnorm : Real.exp Real.eulerMascheroniConstant *
      (Real.exp (-Real.eulerMascheroniConstant) / (Real.log level / s)) = s / Real.log level := by
    calc
      _ = (Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant)) * s / Real.log level := by
        field_simp [hL.ne', hs.ne']
        <;> ring
      _ = _ := by rw [hcancel, one_mul]
  have hh := mul_le_mul_of_nonneg_left hlower (Real.exp_pos Real.eulerMascheroniConstant).le
  rw [mul_sub, hnorm] at hh
  simpa only [D, mul_assoc] using hh

/-- The uniform Q theorem consumed by the canonical finite weighted
tree. The successful depth tail is removed only under its exact proved
cardinality condition; the unrelated outer-history terminal charge is
not identified with that finite tail. -/
theorem exists_iwaniecCubicMain_lower_bound :
    ∃ C D : Real, 0 < C ∧ 0 < D ∧ ∀ (r y : Nat) (s : Real), 0 < r →
      1 < (y : Real) → 2 ≤ s → s ≤ iwaniecPaperXi (y : Real) →
      2 ≤ Real.exp (Real.log (y : Real) / s) →
      (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / s))).card < 2 * r →
      (s - iwaniecEvenSieveSeries s) / Real.log (y : Real) -
        D * Real.exp (-Real.sqrt (Real.log (y : Real) / s)) -
        C * iwaniecAuxWeightPower y s * iwaniecAuxG 2 s / Real.log (y : Real) ^ 2 <
      Real.exp Real.eulerMascheroniConstant *
        iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / s))) := by
  obtain ⟨C, hC, hQ⟩ := exists_iwaniecTheorem4_constant
  obtain ⟨D, hD, hR⟩ := exists_iwaniecPaperR_cutoff_lower
  refine ⟨C, D, hC, hD, ?_⟩
  intro r y s hr hy hs hsξ hcut hcard
  have he : Even (2 * r) := ⟨r, by omega⟩
  have hsdom : iwaniecAuxGStart (2 * r) ≤ s := by simpa only [iwaniecAuxGStart, if_pos he] using hs
  have hq := hQ (2 * r) (by omega) y s hy hsdom hsξ
  have hrank : ((2 * r : Nat) : Real) / (((2 * r : Nat) : Real) + 1) ≤ 1 :=
    (div_le_one₀ (by positivity)).mpr (by linarith)
  have hW := (iwaniecAuxWeightPower_pos (y : Real) (by linarith : 1 ≤ s)).le
  have hG := (iwaniecAuxG_pos 2 hs).le
  have hGsame : iwaniecAuxG (2 * r) s = iwaniecAuxG 2 s := by
    simp only [iwaniecAuxG, he, even_two, if_true]
  have hprofile : iwaniecParitySieveProfile (2 * r) s = iwaniecEvenSieveSeries s := by
    simp only [iwaniecParitySieveProfile, he, if_true]
  rw [hGsame, hprofile] at hq
  have herror := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrank hC.le) hW) hG) (sq_nonneg (Real.log (y : Real)))
  simp only [mul_one] at herror
  have hq' := hq.trans_le (add_le_add le_rfl herror)
  have hr' := hR y s hy (by linarith) hcut
  rw [iwaniecCubicWeightedMainExpansion_paperQ_no_tail hr s hcard, mul_sub, sub_div]
  linarith only [hq', hr']

/-- The actual finite tree at the moving 2+delta sieve limit. Its
depth is chosen explicitly to discharge the successful-tail condition.
The remaining error terms must fit in this quantitative positive gap. -/
theorem exists_iwaniecCubicMain_moving_margin :
    ∃ C D : Real, 0 < C ∧ 0 < D ∧ ∀ (y : Nat) (δ : Real),
      1 < (y : Real) → 0 ≤ δ → δ ≤ 1 → 2 + δ ≤ iwaniecPaperXi (y : Real) →
      2 ≤ Real.exp (Real.log (y : Real) / (2 + δ)) →
      (2 + δ) * δ / (3 * Real.log (y : Real)) -
        D * Real.exp (-Real.sqrt (Real.log (y : Real) / (2 + δ))) -
        C * iwaniecAuxWeightPower y (2 + δ) * iwaniecAuxG 2 (2 + δ) / Real.log (y : Real) ^ 2 <
      Real.exp Real.eulerMascheroniConstant *
        iwaniecCubicWeightedMainExpansion
          ((iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))).card + 1) y
          (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))) := by
  obtain ⟨C, D, hC, hD, hmain⟩ := exists_iwaniecCubicMain_lower_bound
  refine ⟨C, D, hC, hD, ?_⟩
  intro y δ hy hδ hδ1 hsξ hcut
  have hL := Real.log_pos hy
  have hs : 0 < 2 + δ := by linarith
  have hmargin := mul_le_mul_of_nonneg_left (iwaniecNormalizedLowerMain_two_add_margin hδ hδ1)
    (div_nonneg hs.le hL.le)
  have hmargin' : (2 + δ) * δ / (3 * Real.log (y : Real)) ≤
      ((2 + δ) - iwaniecEvenSieveSeries (2 + δ)) / Real.log (y : Real) := by
    dsimp only [iwaniecNormalizedLowerMain] at hmargin
    convert hmargin using 1 <;> field_simp [hL.ne', hs.ne'] <;> ring
  have hh := hmain ((iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))).card + 1)
    y (2 + δ) (by omega) hy (by linarith) hsξ hcut (by omega)
  linarith only [hmargin', hh]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxTauUniform -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem iwaniecAuxWeightPower_monotoneOn (level : Real) :
    MonotoneOn (iwaniecAuxWeightPower level) (Set.Ici (1 : Real)) := by
  intro s hs t ht hst
  have hbase := iwaniecAuxWeightBase_monotoneOn level hs ht hst
  unfold iwaniecAuxWeightPower
  exact (Real.rpow_le_rpow (iwaniecAuxWeightBase_pos level hs).le hbase (by linarith [hs.out])).trans
    (Real.rpow_le_rpow_of_exponent_le (iwaniecAuxWeightBase_one_le level ht) (by linarith only [hst]))

theorem iwaniecAuxTau_antitoneOn_closed (rank : Nat) {level : Real} (hy : 1 < level) :
    AntitoneOn (iwaniecAuxTau rank level) (Set.Icc iwaniecAuxSZero (iwaniecPaperXi level)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro s hs
    exact (iwaniecAuxTau_hasDerivAt rank hy (by linarith [hs.1, iwaniecAuxSZero_large])).continuousAt.continuousWithinAt
  · intro s hs
    have hsi := interior_subset hs
    exact (iwaniecAuxTau_hasDerivAt rank hy (by linarith [hsi.1, iwaniecAuxSZero_large])).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (iwaniecAuxTau_deriv_neg rank hy hs.1 hs.2.le).le

theorem eventually_iwaniecAuxTau_le_four :
    ∀ᶠ level : Real in atTop, 1 < level ∧ 2 ≤ iwaniecPaperXi level ∧
      ∀ (rank : Nat) (s : Real), 2 ≤ s → s ≤ iwaniecPaperXi level → iwaniecAuxTau rank level s ≤ 4 := by
  let K := 10 * iwaniecAuxSZero ^ 3 * Real.log iwaniecAuxSZero ^ 5
  have hs0 : 1 ≤ iwaniecAuxSZero := by linarith [iwaniecAuxSZero_large]
  filter_upwards [eventually_iwaniecWeightPower_fixed_linear_bound hs0,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 K),
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop iwaniecAuxSZero]
    with level hweight hlog hξ
  have hy := hweight.1
  have hL1 : 1 ≤ Real.log level := (le_max_left _ _).trans hlog
  have hKL : K ≤ Real.log level := (le_max_right _ _).trans hlog
  have hsmall : K / Real.log level ^ 2 ≤ 1 :=
    (div_le_one₀ (sq_pos_of_pos (Real.log_pos hy))).mpr (by nlinarith only [hL1, hKL])
  have hW0 : iwaniecAuxWeightPower level iwaniecAuxSZero ≤ 2 := by
    have hh := hweight.2
    change iwaniecAuxWeightPower level iwaniecAuxSZero ≤ 1 + K / Real.log level ^ 2 at hh
    linarith
  refine ⟨hy, by linarith [iwaniecAuxSZero_large], ?_⟩
  intro rank s hs hsξ
  have htop : iwaniecAuxTau rank level iwaniecAuxSZero ≤ 4 := by
    have hG := iwaniecAuxG_le_two (rank + 1) (s := iwaniecAuxSZero) (by linarith [iwaniecAuxSZero_large])
    have hG0 := (iwaniecAuxG_pos (rank + 1) (s := iwaniecAuxSZero) (by linarith [iwaniecAuxSZero_large])).le
    have hh := mul_le_mul hW0 hG hG0 (by norm_num : (0 : Real) ≤ 2)
    exact hh.trans (by norm_num)
  by_cases hlow : s ≤ iwaniecAuxSZero
  · have hWs := (iwaniecAuxWeightPower_monotoneOn level (show 1 ≤ s by linarith) hs0 hlow).trans hW0
    have hGs := iwaniecAuxG_le_two (rank + 1) hs
    have hh := mul_le_mul hWs hGs (iwaniecAuxG_pos (rank + 1) hs).le (by norm_num : (0 : Real) ≤ 2)
    exact hh.trans (by norm_num)
  · exact (iwaniecAuxTau_antitoneOn_closed rank hy ⟨le_rfl, hξ⟩ ⟨le_of_not_ge hlow, hsξ⟩ (le_of_not_ge hlow)).trans htop

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSmallParameterBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniecWeightPower_small_parameter_bound :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ s : Real, 1 ≤ s → s ≤ 3 →
      iwaniecAuxWeightPower level s ≤ 2 := by
  let K : Real := 10 * 3 ^ 3 * Real.log 3 ^ 5
  filter_upwards [eventually_iwaniecWeightPower_fixed_linear_bound (t := 3) (by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 K)] with level hfixed hlog
  have hL1 : 1 ≤ Real.log level := (le_max_left _ _).trans hlog
  have hKL : K ≤ Real.log level := (le_max_right _ _).trans hlog
  have hsmall : K / Real.log level ^ 2 ≤ 1 := by
    apply (div_le_one₀ (sq_pos_of_pos (Real.log_pos hfixed.1))).mpr
    nlinarith only [hL1, hKL]
  have hthree : iwaniecAuxWeightPower level 3 ≤ 2 := by
    have hh := hfixed.2
    change iwaniecAuxWeightPower level 3 ≤ 1 + K / Real.log level ^ 2 at hh
    linarith only [hh, hsmall]
  refine ⟨hfixed.1, ?_⟩
  intro s hs hs3
  exact (iwaniecAuxWeightPower_monotoneOn level hs (by norm_num : (3 : Real) ∈ Set.Ici 1) hs3).trans hthree

theorem eventually_iwaniecEulerError_small_parameter {D : Real} (hD : 0 ≤ D) :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ s : Real, 2 ≤ s → s ≤ 3 →
      D * Real.exp (-Real.sqrt (Real.log level / s)) ≤ 1 / Real.log level ^ 2 := by
  filter_upwards [eventually_iwaniec_source_four_three hD,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with level hsource hlog
  have hL := Real.log_pos hsource.1
  refine ⟨hsource.1, ?_⟩
  intro s hs hs3
  have hE : Real.exp (-Real.sqrt (Real.log level / s)) ≤ Real.exp (-Real.sqrt (Real.log level / 6)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL.le (by linarith) (by linarith : s ≤ 6)))
  have hnormal : (2 : Real) / Real.log level ^ 4 ≤ 1 / Real.log level ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos hL 4) (sq_pos_of_pos hL)).mpr
    have hsq : 2 ≤ Real.log level ^ 2 := by nlinarith only [hlog]
    have hh := mul_nonneg (sq_nonneg (Real.log level)) (sub_nonneg.mpr hsq)
    nlinarith only [hh]
  exact (mul_le_mul_of_nonneg_left hE hD).trans
    ((hsource.2 2).le.trans
      ((div_le_div_of_nonneg_right (iwaniecAuxG_le_two 2 (s := 4) (by norm_num)) (pow_nonneg hL.le 4)).trans hnormal))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecUnscaledMovingMargin -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- Consume the exact ordinary profile formula before cancelling the
Euler normalization. This retains the coefficient needed by Vaughan's
moving parameter, on the actual finite tree at its explicit full depth. -/
theorem exists_iwaniecCubicMain_unscaled_moving_margin :
    ∃ C D : Real, 0 < C ∧ 0 < D ∧ ∀ (y : Nat) (δ : Real),
      1 < (y : Real) → 0 ≤ δ → δ ≤ 1 → 2 + δ ≤ iwaniecPaperXi (y : Real) →
      2 ≤ Real.exp (Real.log (y : Real) / (2 + δ)) →
      δ / Real.log (y : Real) -
        D * Real.exp (-Real.sqrt (Real.log (y : Real) / (2 + δ))) -
        C * iwaniecAuxWeightPower y (2 + δ) * iwaniecAuxG 2 (2 + δ) / Real.log (y : Real) ^ 2 <
        iwaniecCubicWeightedMainExpansion
          ((iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))).card + 1) y
          (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))) := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hmain⟩ := exists_iwaniecCubicMain_lower_bound
  let C := Real.exp (-Real.eulerMascheroniConstant) * C₀
  let D := Real.exp (-Real.eulerMascheroniConstant) * D₀
  refine ⟨C, D, by dsimp [C]; positivity, by dsimp [D]; positivity, ?_⟩
  intro y δ hy hδ hδ1 hsξ hcut
  have hL := Real.log_pos hy
  have hs2 : 2 ≤ 2 + δ := by linarith
  have hs4 : 2 + δ ≤ 4 := by linarith
  have hsource := hmain ((iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))).card + 1)
    y (2 + δ) (by omega) hy hs2 hsξ hcut (by omega)
  have hcancel : Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add]
    simp
  have hright (m : Real) : Real.exp (-Real.eulerMascheroniConstant) * (Real.exp Real.eulerMascheroniConstant * m) = m := by
    rw [← mul_assoc, hcancel, one_mul]
  have hnormal : Real.exp (-Real.eulerMascheroniConstant) *
      (((2 + δ) - iwaniecEvenSieveSeries (2 + δ)) / Real.log (y : Real)) =
      2 * Real.log (1 + δ) / Real.log (y : Real) := by
    rw [iwaniecEvenSieveSeries_explicit hs2 hs4, show (2 + δ) - 1 = 1 + δ by ring]
    calc
      _ = (Real.exp (-Real.eulerMascheroniConstant) * Real.exp Real.eulerMascheroniConstant) *
          (2 * Real.log (1 + δ) / Real.log (y : Real)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hm := mul_lt_mul_of_pos_left hsource (Real.exp_pos (-Real.eulerMascheroniConstant))
  rw [mul_sub, mul_sub, hnormal, hright] at hm
  have hm' : 2 * Real.log (1 + δ) / Real.log (y : Real) -
      D * Real.exp (-Real.sqrt (Real.log (y : Real) / (2 + δ))) -
      C * iwaniecAuxWeightPower y (2 + δ) * iwaniecAuxG 2 (2 + δ) / Real.log (y : Real) ^ 2 <
      iwaniecCubicWeightedMainExpansion
        ((iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))).card + 1) y
        (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))) := by
    dsimp only [C, D]
    convert hm using 1 <;> ring
  have hlog := Real.le_log_one_add_of_nonneg hδ
  have hhalf : δ / 2 ≤ 2 * δ / (δ + 2) := by
    apply (le_div_iff₀ (show 0 < δ + 2 by linarith)).mpr
    have hsq := mul_le_mul_of_nonneg_left hδ1 hδ
    nlinarith only [hsq, hδ]
  have hlower := div_le_div_of_nonneg_right
    (show δ ≤ 2 * Real.log (1 + δ) by linarith only [hhalf, hlog]) hL.le
  linarith only [hm', hlower]

/-- Uniform small-parameter lower bound for the actual finite tree.
All analytic cutoff conditions and errors are discharged above one
threshold independent of delta; only its literal range remains. -/
theorem exists_iwaniecCubicMain_uniform_small_parameter :
    ∃ B Y : Real, 0 < B ∧ 1 < Y ∧ ∀ (y : Nat) (δ : Real),
      Y ≤ (y : Real) → 0 ≤ δ → δ ≤ 1 →
      δ / Real.log (y : Real) - B / Real.log (y : Real) ^ 2 <
        iwaniecCubicWeightedMainExpansion
          ((iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))).card + 1) y
          (iwaniecStrictPrimePool (Real.exp (Real.log (y : Real) / (2 + δ)))) := by
  obtain ⟨C, D, hC, hD, hmain⟩ := exists_iwaniecCubicMain_unscaled_moving_margin
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    (eventually_iwaniecWeightPower_small_parameter_bound.and
      ((eventually_iwaniecEulerError_small_parameter hD.le).and
        ((tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop 3).and
          (Real.tendsto_log_atTop.eventually_ge_atTop 6))))
  let B := 4 * C + 1
  let Y := max 2 Y₀
  have hY : 1 < Y := lt_of_lt_of_le (by norm_num : (1 : Real) < 2) (le_max_left _ _)
  refine ⟨B, Y, by dsimp [B]; positivity, hY, ?_⟩
  intro y δ hy hδ hδ1
  obtain ⟨hweight, hEuler, hxi, hlog⟩ := hY₀ (y : Real) ((le_max_right _ _).trans hy)
  have hy1 := hweight.1
  have hL := Real.log_pos hy1
  have hs2 : 2 ≤ 2 + δ := by linarith
  have hs3 : 2 + δ ≤ 3 := by linarith
  have hs0 : 0 < 2 + δ := by linarith
  have hsxi : 2 + δ ≤ iwaniecPaperXi (y : Real) := hs3.trans hxi
  have hquot : (2 : Real) ≤ Real.log (y : Real) / (2 + δ) := by
    apply (le_div_iff₀ hs0).mpr
    linarith only [hs3, hlog]
  have hcut : (2 : Real) ≤ Real.exp (Real.log (y : Real) / (2 + δ)) := by
    have hh := Real.add_one_le_exp (Real.log (y : Real) / (2 + δ))
    linarith only [hquot, hh]
  have hW := hweight.2 (2 + δ) (by linarith) hs3
  have hG := iwaniecAuxG_le_two 2 hs2
  have hG0 := (iwaniecAuxG_pos 2 hs2).le
  have hWG : iwaniecAuxWeightPower y (2 + δ) * iwaniecAuxG 2 (2 + δ) ≤ 4 := by
    have hh := mul_le_mul hW hG hG0 (by norm_num : (0 : Real) ≤ 2)
    norm_num at hh
    exact hh
  have hCerr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWG hC.le) (sq_nonneg (Real.log (y : Real)))
  have hCerr' : C * iwaniecAuxWeightPower y (2 + δ) * iwaniecAuxG 2 (2 + δ) / Real.log (y : Real) ^ 2 ≤
      4 * C / Real.log (y : Real) ^ 2 := by
    convert hCerr using 1 <;> ring
  have hDerr := hEuler.2 (2 + δ) hs2 hs3
  have hm := hmain y δ hy1 hδ hδ1 hsxi hcut
  dsimp only [B]
  rw [add_div]
  linarith only [hm, hCerr', hDerr]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanSieveParameters -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Vaughan (1977), equation (7), before any logarithmic transport. -/
def vaughanSieveCutoff (A level : Real) : Real := Real.sqrt level * Real.exp (-A)

def vaughanSieveParameter (A level : Real) : Real := Real.log level / Real.log (vaughanSieveCutoff A level)

def vaughanSieveDelta (A level : Real) : Real := vaughanSieveParameter A level - 2

theorem vaughanSieveCutoff_pos (A : Real) {level : Real} (hy : 0 < level) :
    0 < vaughanSieveCutoff A level := mul_pos (Real.sqrt_pos.mpr hy) (Real.exp_pos _)

theorem vaughanSieveCutoff_eq_exp (A : Real) {level : Real} (hy : 0 < level) :
    vaughanSieveCutoff A level = Real.exp (Real.log level / 2 - A) := by
  have hroot : Real.sqrt level = Real.exp (Real.log level / 2) := by
    rw [Real.exp_half, Real.exp_log hy]
  unfold vaughanSieveCutoff
  rw [hroot, ← Real.exp_add]
  congr 1 <;> ring

theorem vaughanSieveCutoff_log (A : Real) {level : Real} (hy : 0 < level) :
    Real.log (vaughanSieveCutoff A level) = Real.log level / 2 - A := by
  rw [vaughanSieveCutoff_eq_exp A hy, Real.log_exp]

theorem vaughanSieveParameter_eq (A : Real) {level : Real} (hy : 0 < level) :
    vaughanSieveParameter A level = Real.log level / (Real.log level / 2 - A) := by
  rw [vaughanSieveParameter, vaughanSieveCutoff_log A hy]

theorem vaughanSieveDenominator_pos {A level : Real}
    (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) : 0 < Real.log level / 2 - A := by
  have hL := Real.log_pos hy
  linarith only [hL, hlog]

theorem vaughanSieveParameter_bounds {A level : Real}
    (hA : 0 ≤ A) (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    2 ≤ vaughanSieveParameter A level ∧ vaughanSieveParameter A level ≤ 3 := by
  rw [vaughanSieveParameter_eq A (zero_lt_one.trans hy)]
  have hd := vaughanSieveDenominator_pos hy hlog
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith only [hA]
  · apply (div_le_iff₀ hd).mpr
    linarith only [hlog]

theorem vaughanSieveDelta_eq {A level : Real}
    (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    vaughanSieveDelta A level = 2 * A / (Real.log level / 2 - A) := by
  rw [vaughanSieveDelta, vaughanSieveParameter_eq A (zero_lt_one.trans hy)]
  have hd := (vaughanSieveDenominator_pos hy hlog).ne'
  apply (eq_div_iff hd).mpr
  rw [sub_mul, div_mul_cancel₀ _ hd]
  ring

theorem vaughanSieveDelta_bounds {A level : Real}
    (hA : 0 ≤ A) (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    0 ≤ vaughanSieveDelta A level ∧ vaughanSieveDelta A level ≤ 1 := by
  obtain ⟨hl, hu⟩ := vaughanSieveParameter_bounds hA hy hlog
  unfold vaughanSieveDelta
  constructor <;> linarith only [hl, hu]

theorem vaughanSieveDelta_lower {A level : Real}
    (hA : 0 ≤ A) (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    4 * A / Real.log level ≤ vaughanSieveDelta A level := by
  rw [vaughanSieveDelta_eq hy hlog]
  calc
    _ = 2 * A / (Real.log level / 2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (vaughanSieveDenominator_pos hy hlog) (by linarith)

/-- The reciprocal-log cutoff really is the original square-root
cutoff, not a replacement at a nearby natural or logarithmic scale. -/
theorem vaughanSieve_cutoff_transport {A level : Real}
    (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    Real.exp (Real.log level / (2 + vaughanSieveDelta A level)) = vaughanSieveCutoff A level := by
  have hL := (Real.log_pos hy).ne'
  have hX : Real.log (vaughanSieveCutoff A level) ≠ 0 := by
    rw [vaughanSieveCutoff_log A (zero_lt_one.trans hy)]
    exact (vaughanSieveDenominator_pos hy hlog).ne'
  have hs : 2 + vaughanSieveDelta A level = vaughanSieveParameter A level := by
    unfold vaughanSieveDelta
    ring
  rw [hs, vaughanSieveParameter]
  have hquot : Real.log level / (Real.log level / Real.log (vaughanSieveCutoff A level)) =
      Real.log (vaughanSieveCutoff A level) := by field_simp [hL, hX]
  rw [hquot, Real.exp_log (vaughanSieveCutoff_pos A (zero_lt_one.trans hy))]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAMiddleStep -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology
open scoped BigOperators


/-- The genuine middle-rank induction step. Its only induction input is
the count theorem at rank n, on the literal child levels and parameters. -/
theorem eventually_iwaniecPaperA_middle_step :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ (C : Real) (n : Nat) (s : Real),
      2 ≤ C → 1 ≤ n → iwaniecAuxGStart ((n + 1) + 1) ≤ s → s ≤ iwaniecPaperXi level →
      (n : Real) + 1 ≤ 2 * Real.log level / Real.log (Real.log level) →
      (∀ y t : Real, 1 < y → iwaniecAuxGStart (n + 1) ≤ t → t ≤ iwaniecPaperXi y →
        (iwaniecPaperA n y t : Real) ≤ iwaniecPaperAMajorant C n y t) →
      (iwaniecPaperA (n + 1) level s : Real) ≤ iwaniecPaperAMajorant C (n + 1) level s := by
  obtain ⟨K, hK, hchildBound⟩ := exists_iwaniecPaperBand_child_majorant_bound
  filter_upwards [eventually_iwaniecPaperA_far_relative_bound,
    eventually_iwaniec_rank_step_absorption (C := 1) (by norm_num),
    eventually_iwaniecXi_error_le_inv_log_sq (100 * K),
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop iwaniecAuxSZero,
    Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with level hfar hslack herror hξ hlog
  have hy := hfar.1
  refine ⟨hy, ?_⟩
  intro C n s hC hn hs hsξ hnRange hIH
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hlevel0 : 0 ≤ level := by linarith only [hy]
  let L := Real.log level
  let ξ := iwaniecPaperXi level
  let S := max (iwaniecCorollaryThreeDomainStart (n + 1)) s
  let q := (L ^ 2)⁻¹
  let B := (iwaniecAuxWeightPower level s * iwaniecAuxG ((n + 1) + 1) s / L ^ 2) * level
  let W₀ := iwaniecAuxWeightPower level iwaniecAuxSZero
  let f := (n : Real) / ((n : Real) + 1)
  let fp := ((n : Real) + 1) / ((n : Real) + 2)
  have hL : 0 < L := Real.log_pos hy
  have hq : 0 ≤ q := inv_nonneg.mpr (sq_nonneg L)
  have hq1 : q ≤ 1 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 1) (one_le_pow₀ hlog.le : 1 ≤ L ^ 2)
    simpa only [one_div, inv_one] using hh
  have hstart1 : 1 ≤ iwaniecAuxGStart ((n + 1) + 1) := by unfold iwaniecAuxGStart; split_ifs <;> norm_num
  have hs1 : 1 ≤ s := hstart1.trans hs
  have hW := (iwaniecAuxWeightPower_pos level hs1).le
  have hG := (iwaniecAuxG_pos_exactDomain ((n + 1) + 1) hs).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW₀1 : 1 ≤ W₀ := Real.one_le_rpow
    (iwaniecAuxWeightBase_one_le level (by linarith [iwaniecAuxSZero_large])) (by linarith [iwaniecAuxSZero_large])
  have hW₀ : 0 ≤ W₀ := by linarith
  have hf : (1 / 2 : Real) ≤ f := iwaniec_rank_ratio_ge_half hn
  have hfp : (1 / 2 : Real) ≤ fp := by
    have hh := iwaniec_rank_ratio_ge_half (show 1 ≤ n + 1 by omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : Real) + 1 = 2 by norm_num] using hh
  have hmainId : iwaniecPaperAMajorant C (n + 1) level s = C * fp * B := by
    unfold iwaniecPaperAMajorant
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : Real) + 1 = 2 by norm_num]
    dsimp [fp, B]
    ring
  obtain ⟨hcountEq, hGEq⟩ := iwaniecPaperA_recursion_parameter (n + 1) hy hs
  have hSdom : iwaniecCorollaryThreeDomainStart (n + 1) ≤ S := le_max_left _ _
  have hDoms0 : iwaniecCorollaryThreeDomainStart (n + 1) ≤ iwaniecAuxSZero := by
    have hh := (iwaniecCorollaryThreeDomainStart_bounds (n + 1)).2
    linarith [iwaniecAuxSZero_large]
  have hSξ : S ≤ ξ := max_le (hDoms0.trans hξ) hsξ
  have hS2 : 2 ≤ S := (iwaniecCorollaryThreeDomainStart_bounds (n + 1)).1.trans hSdom
  have hξsub : 0 < ξ - 1 := by linarith [iwaniecAuxSZero_large]
  have hfarBound : (iwaniecPaperA (n + 1) level (ξ - 1) : Real) ≤ B * q := by
    have hh := hfar.2 (n + 1) s hs hsξ
    convert hh using 1 <;> dsimp [B, q, L, ξ] <;> field_simp [hL.ne'] <;> ring
  rw [hmainId]
  by_cases hST : S ≤ ξ - 1
  · let E := Real.exp (-Real.sqrt (L / ξ))
    let e := 100 * K * ξ ^ 2 * E
    let M := (iwaniecAuxWeightPower level (max iwaniecAuxSZero S) * iwaniecAuxG ((n + 1) + 1) S / L ^ 2) * level
    let childSum := ∑ p ∈ iwaniecStrictPrimeBand (Real.exp (L / (ξ - 1))) (Real.exp (L / S)),
      iwaniecPaperChildMajorantTerm (n + 1) level p
    have he : e ≤ q := herror.2
    have he0 : 0 ≤ e := by dsimp [e, E]; positivity
    have hmaxS : max iwaniecAuxSZero S = max iwaniecAuxSZero s := by
      dsimp [S]
      rw [← max_assoc, max_eq_left hDoms0]
    have hweight : iwaniecAuxWeightPower level (max iwaniecAuxSZero S) ≤ iwaniecAuxWeightPower level s * W₀ := by
      rw [hmaxS]
      exact iwaniecWeightPower_max_bound hs1
    have hM : M ≤ B * W₀ := by
      have hh := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hweight hG) (sq_nonneg L))
        (show 0 ≤ level by linarith)
      dsimp [M]
      rw [hGEq]
      convert hh using 1 <;> dsimp [B] <;> ring
    have hsource := hchildBound (n + 1) level S hy hξ hSdom hSξ
    have hsource' : childSum ≤ M * (1 + e) := by
      convert hsource using 1 <;> dsimp [childSum, iwaniecPaperChildMajorantTerm, M, e, E, L, ξ] <;> ring
    have hchildSum : childSum ≤ B * W₀ * (1 + q) :=
      hsource'.trans (mul_le_mul hM (add_le_add le_rfl he) (by linarith) (mul_nonneg hB hW₀))
    have hcounts := iwaniecPaperA_child_count_sum_le n hy hξ hSdom hIH
    have hcountBound : (iwaniecPaperA (n + 1) level s : Real) ≤ B * q + C * f * (B * W₀ * (1 + q)) := by
      rw [hcountEq, iwaniecPaperA_successor_band_recursion n hy hSdom hST, Nat.cast_add]
      exact add_le_add hfarBound (hcounts.trans
        (mul_le_mul_of_nonneg_left hchildSum (mul_nonneg hC0 (show 0 ≤ f by linarith only [hf]))))
    have hbudget := iwaniec_middle_step_budget hB hq hC hf hW₀1
    have hstep : f * (1 + 4 * q) * W₀ ≤ fp := by
      have hh := (hslack n hnRange).le
      convert hh using 1 <;> dsimp [f, fp, W₀, q, L] <;> ring
    have hscaled := mul_le_mul_of_nonneg_left hstep (show 0 ≤ C * B by positivity)
    have hh := hcountBound.trans (hbudget.trans hscaled)
    convert hh using 1 <;> ring
  · have horder := iwaniecPaperA_antitone_parameter (n + 1) hy hξsub (le_of_not_ge hST)
    have hcount : (iwaniecPaperA (n + 1) level s : Real) ≤ B * q := by
      rw [hcountEq]
      exact (show (iwaniecPaperA (n + 1) level S : Real) ≤ iwaniecPaperA (n + 1) level (ξ - 1) by
        exact_mod_cast horder).trans hfarBound
    have hCfp : 1 ≤ C * fp := by
      have hh := mul_le_mul hC hfp (by norm_num : (0 : Real) ≤ 1 / 2) (by linarith : 0 ≤ C)
      nlinarith only [hh]
    have hlast := mul_le_mul_of_nonneg_right hCfp hB
    have hfirst : B * q ≤ B := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 hB
    exact hcount.trans (hfirst.trans (by simpa only [one_mul] using hlast))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperABaseCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem iwaniecPaperA_zero_of_one_lt {level : Real} (hy : 1 < level) (s : Real) :
    iwaniecPaperA 0 level s = 1 := by
  unfold iwaniecPaperA iwaniecPaperSupportCount
  simp [iwaniecCubicRealProductCount, iwaniecCubicRealAdmissible, hy]

theorem iwaniecPaperA_one_eq_prime_card {level s : Real} (hy : 1 < level) (hs : 2 ≤ s) :
    iwaniecPaperA 1 level s =
      1 + (iwaniecStrictPrimePool (Real.exp (Real.log level / s))).card := by
  have hh := iwaniecPaperA_odd_recursion 0 hy hs
  norm_num only [Nat.mul_zero, Nat.zero_add] at hh
  rw [hh]
  have hsum : (∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)),
      iwaniecPaperA 0 (level / (p : Real)) (Real.log level / Real.log (p : Real) - 1)) =
      ∑ _p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s)), (1 : Nat) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpPrime, hpUpper⟩ := mem_iwaniecStrictPrimePool.mp hp
    have hp0 : (0 : Real) < p := by exact_mod_cast hpPrime.pos
    have hpLevel := hpUpper.trans_le (iwaniecPaperCutoff_le_level hy (by linarith))
    have hchild : 1 < level / (p : Real) := (one_lt_div hp0).mpr hpLevel
    exact iwaniecPaperA_zero_of_one_lt hchild _
  rw [hsum]
  simp

theorem iwaniecStrictPrimePool_card_add_one_le {z : Real} (hz : 1 ≤ z) :
    ((iwaniecStrictPrimePool z).card : Real) + 1 ≤ z := by
  have hsub : iwaniecStrictPrimePool z ⊆ Finset.Icc 2 (Nat.floor z) := by
    intro p hp
    obtain ⟨hprime, hpz⟩ := mem_iwaniecStrictPrimePool.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_floor hpz.le⟩
  have hfloor : 1 ≤ Nat.floor z := by exact (Nat.le_floor_iff (by linarith)).mpr (by simpa using hz)
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hn : (iwaniecStrictPrimePool z).card + 1 ≤ Nat.floor z := by omega
  have hh : ((iwaniecStrictPrimePool z).card : Real) + 1 ≤ (Nat.floor z : Real) := by exact_mod_cast hn
  exact hh.trans (Nat.floor_le (by linarith))

theorem iwaniecPaperA_one_le_sqrt {level s : Real} (hy : 1 < level) (hs : 2 ≤ s) :
    (iwaniecPaperA 1 level s : Real) ≤ Real.sqrt level := by
  have hL := Real.log_pos hy
  have hcutoff : 1 ≤ Real.exp (Real.log level / s) := Real.one_le_exp (by positivity)
  rw [iwaniecPaperA_one_eq_prime_card hy hs, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ Real.exp (Real.log level / s) := by
      have hh := iwaniecStrictPrimePool_card_add_one_le hcutoff
      linarith only [hh]
    _ ≤ Real.exp (Real.log level / 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL.le (by norm_num) hs)
    _ = Real.sqrt level := by rw [Real.exp_half, Real.exp_log (by linarith)]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecInductionBaseScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniecXi_exponent_le_quarter_log {D : Real} (hD : 0 ≤ D) :
    ∀ᶠ y : Real in atTop, 1 < Real.log y ∧ 2 ≤ iwaniecPaperXi y ∧
      iwaniecPaperXi y * Real.log (iwaniecPaperXi y) +
        iwaniecPaperXi y * Real.log (Real.log (iwaniecPaperXi y)) + D * iwaniecPaperXi y ≤ Real.log y / 4 := by
  filter_upwards [eventually_gt_atTop (1 : Real), Real.tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop (Real.exp 1),
    tendsto_iwaniecLogLogThree_atTop.eventually_ge_atTop (max 16 (8 * D))]
    with y hy hL hξ hu
  let u := Real.log (Real.log (3 * y))
  let ξ := iwaniecPaperXi y
  have hu16 : 16 ≤ u := (le_max_left _ _).trans hu
  have huD : 8 * D ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hξ2 : 2 ≤ ξ := Real.exp_one_gt_two.le.trans hξ
  have hξ0 : 0 < ξ := by linarith
  have hlogξ1 : 1 ≤ Real.log ξ := by
    have hh := Real.log_le_log (Real.exp_pos 1) hξ
    simpa only [Real.log_exp] using hh
  have hlogξu : Real.log ξ ≤ u := by
    have hh := Real.log_le_log hξ0 (iwaniecPaperXi_le_exp_loglog hy (by linarith))
    simpa only [Real.log_exp] using hh
  have hloglog : Real.log (Real.log ξ) ≤ u := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < Real.log ξ by linarith)
    linarith
  have hpow : u ^ 2 ≤ u ^ (11 / 5 : Real) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ u by linarith) (show (2 : Real) ≤ 11 / 5 by norm_num)
    simpa only [Real.rpow_two] using hh
  have hcoef : 2 * u + D ≤ u ^ (11 / 5 : Real) / 4 := by
    have hquad : 0 ≤ u * (u - 16) := mul_nonneg hu0.le (sub_nonneg.mpr hu16)
    nlinarith only [hquad, huD, hu16, hpow]
  have hscale : ξ * u ^ (11 / 5 : Real) = Real.log y := by
    change (Real.log y / u ^ (11 / 5 : Real)) * u ^ (11 / 5 : Real) = Real.log y
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu0 (11 / 5 : Real)).ne'
  refine ⟨hL, hξ2, ?_⟩
  calc
    _ ≤ ξ * (2 * u + D) := by
      have h1 := mul_le_mul_of_nonneg_left hlogξu hξ0.le
      have h2 := mul_le_mul_of_nonneg_left hloglog hξ0.le
      nlinarith only [h1, h2]
    _ ≤ ξ * (u ^ (11 / 5 : Real) / 4) := mul_le_mul_of_nonneg_left hcoef hξ0.le
    _ = Real.log y / 4 := by rw [← mul_div_assoc, hscale]

/-- The original base-rank scale (4.7), with an arbitrary fixed positive
coefficient in the source exponent. -/
theorem eventually_iwaniec_source_four_seven {D : Real} (hD : 0 ≤ D) :
    ∀ᶠ y : Real in atTop, 1 < y ∧ 2 ≤ iwaniecPaperXi y ∧
      Real.log y ^ 2 / Real.sqrt y <
        Real.exp (-iwaniecPaperXi y * Real.log (iwaniecPaperXi y) -
          iwaniecPaperXi y * Real.log (Real.log (iwaniecPaperXi y)) - D * iwaniecPaperXi y) := by
  have hlim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hsmall := hlim.eventually (Iio_mem_nhds (show (0 : Real) < 1 / 16 by norm_num))
  filter_upwards [eventually_gt_atTop (1 : Real), eventually_iwaniecXi_exponent_le_quarter_log hD, hsmall]
    with y hy hdata hlog
  let L := Real.log y
  have hL : 0 < L := Real.log_pos hy
  have hlogsmall : Real.log L ≤ L / 16 := by
    have hh := (div_lt_iff₀ hL).mp (show Real.log L / L < 1 / 16 from hlog)
    linarith only [hh]
  have hnum : Real.exp (2 * Real.log L) = L ^ 2 := by
    calc
      _ = Real.exp (Real.log L) ^ 2 := by simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log L) 2
      _ = _ := by rw [Real.exp_log hL]
  have hroot : Real.sqrt y = Real.exp (L / 2) := by rw [Real.exp_half, Real.exp_log (show 0 < y by linarith)]
  refine ⟨hy, hdata.2.1, ?_⟩
  change L ^ 2 / Real.sqrt y < _
  rw [← hnum, hroot, ← Real.exp_sub]
  apply Real.exp_lt_exp.mpr
  have hF := hdata.2.2
  dsimp [L] at hlogsmall hL ⊢
  linarith only [hF, hlogsmall, hL]

theorem eventually_iwaniec_sqrt_le_aux_normalization :
    ∀ᶠ y : Real in atTop, 1 < y ∧ ∀ (rank : Nat) (s : Real),
      iwaniecAuxGStart rank ≤ s → s ≤ iwaniecPaperXi y →
        Real.sqrt y ≤ (y / Real.log y ^ 2) * iwaniecAuxG rank s := by
  obtain ⟨D, hD, hGbound⟩ := iwaniecAuxG_sharp_decay_bounds
  filter_upwards [eventually_iwaniec_source_four_seven hD.le] with y hy
  refine ⟨hy.1, ?_⟩
  intro rank s hs hsξ
  have hξ := (hGbound rank (iwaniecPaperXi y) hy.2.1).1
  have hG : Real.log y ^ 2 / Real.sqrt y ≤ iwaniecAuxG rank s := by
    have hmain : Real.log y ^ 2 / Real.sqrt y ≤ iwaniecAuxG rank (iwaniecPaperXi y) := by
      have hh := hy.2.2.le
      unfold iwaniecAuxSharpExponent at hξ
      exact hh.trans (by convert hξ using 1 <;> congr 1 <;> ring)
    exact hmain.trans (iwaniecAuxG_antitoneOn_exactDomain rank hs (hs.trans hsξ) hsξ)
  have hroot : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith [hy.1])
  have hfirst := (div_le_iff₀ hroot).mp hG
  have hsecond := mul_le_mul_of_nonneg_right hfirst hroot.le
  have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by linarith [hy.1])
  rw [mul_assoc, ← pow_two, hsq] at hsecond
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos (Real.log_pos hy.1))).mpr
  nlinarith only [hsecond]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperARankOne -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- The base case of the actual count induction, simultaneously for all
real levels, with the source rank prefactor still present. -/
theorem exists_iwaniecPaperA_rank_one_constant :
    ∃ C₀ : Real, 0 < C₀ ∧ ∀ C : Real, C₀ ≤ C → ∀ level s : Real,
      1 < level → 2 ≤ s → s ≤ iwaniecPaperXi level →
        (iwaniecPaperA 1 level s : Real) ≤ iwaniecPaperAMajorant C 1 level s := by
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 eventually_iwaniec_sqrt_le_aux_normalization
  let Y := max (Y₀ + 1) (Real.exp 12288)
  let C₀ := max 2 ((1 + Real.log Y) ^ 3 / iwaniecAuxM (2 * Real.log Y))
  have hC₀2 : 2 ≤ C₀ := le_max_left _ _
  have hlogY : 12288 ≤ Real.log Y := by
    have hh := Real.log_le_log (Real.exp_pos (12288 : Real)) (le_max_right (Y₀ + 1) (Real.exp 12288))
    simpa only [Real.log_exp] using hh
  refine ⟨C₀, by linarith, ?_⟩
  intro C hC level s hy hs hsξ
  have hC2 : 2 ≤ C := hC₀2.trans hC
  have hStart : iwaniecAuxGStart (1 + 1) ≤ s := by simpa [iwaniecAuxGStart] using hs
  by_cases hyY : level ≤ Y
  · exact iwaniecPaperA_bounded_level_bound hlogY ((le_max_right _ _).trans hC)
      (le_refl 1) hy hyY hStart hsξ
  · have hYlevel : Y₀ ≤ level := by
      have hYlow : Y₀ + 1 ≤ Y := le_max_left _ _
      linarith
    have hnormal := (hY₀ level hYlevel).2 2 s hStart hsξ
    have hW : 1 ≤ iwaniecAuxWeightPower level s :=
      Real.one_le_rpow (iwaniecAuxWeightBase_one_le level (by linarith)) (by linarith)
    have hcf : 1 ≤ C / 2 := by linarith only [hC2]
    have hcoef : 1 ≤ (C / 2) * iwaniecAuxWeightPower level s := by
      have hh := mul_le_mul hcf hW (by norm_num : (0 : Real) ≤ 1) (by linarith : 0 ≤ C / 2)
      simpa only [one_mul] using hh
    have hT : 0 ≤ (level / Real.log level ^ 2) * iwaniecAuxG 2 s :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (iwaniecAuxG_pos 2 hs).le
    have hscaled := mul_le_mul_of_nonneg_right hcoef hT
    calc
      _ ≤ Real.sqrt level := iwaniecPaperA_one_le_sqrt hy hs
      _ ≤ (level / Real.log level ^ 2) * iwaniecAuxG 2 s := hnormal
      _ ≤ iwaniecPaperAMajorant C 1 level s := by
        unfold iwaniecPaperAMajorant
        norm_num only [Nat.cast_one, show (1 : Nat) + 1 = 2 by norm_num, show (1 : Real) + 1 = 2 by norm_num]
        convert hscaled using 1 <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperACountBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- Uniform bound on the actual support count. The domain is the actual
G_(r+1) domain; it is not identified with a different printed endpoint. -/
theorem exists_iwaniecPaperA_count_bound :
    ∃ C : Real, 0 < C ∧ ∀ rank : Nat, 1 ≤ rank → ∀ level s : Real,
      1 < level → iwaniecAuxGStart (rank + 1) ≤ s → s ≤ iwaniecPaperXi level →
        (iwaniecPaperA rank level s : Real) ≤ iwaniecPaperAMajorant C rank level s := by
  obtain ⟨C₁, _hC₁, hbase⟩ := exists_iwaniecPaperA_rank_one_constant
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    (eventually_iwaniecPaperA_middle_step.and
      (eventually_iwaniecPaperA_saturated_step.and (Real.tendsto_log_atTop.eventually_gt_atTop 1)))
  let Y := max Y₀ (Real.exp 12288)
  let CY := (1 + Real.log Y) ^ 3 / iwaniecAuxM (2 * Real.log Y)
  let C := max C₁ (max 2 CY)
  have hCbase : C₁ ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCY : CY ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hlogY : 12288 ≤ Real.log Y := by
    have hh := Real.log_le_log (Real.exp_pos (12288 : Real)) (le_max_right Y₀ (Real.exp 12288))
    simpa only [Real.log_exp] using hh
  have hC : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
      intro hr level s hy hs hsξ
      by_cases hrone : rank = 1
      · subst rank
        have hs2 : 2 ≤ s := by simpa [iwaniecAuxGStart] using hs
        exact hbase C hCbase level s hy hs2 hsξ
      · have hr2 : 2 ≤ rank := by omega
        by_cases hyY : level ≤ Y
        · exact iwaniecPaperA_bounded_level_bound hlogY hCY hr hy hyY hs hsξ
        · have hYlevel : Y₀ ≤ level := (le_max_left _ _).trans (le_of_not_ge hyY)
          obtain ⟨hmid, hsat, hL⟩ := hY₀ level hYlevel
          by_cases hlarge : 2 * Real.log level / Real.log (Real.log level) ≤ (rank : Real)
          · have hthreshold : 2 < 2 * Real.log level / Real.log (Real.log level) := by
              apply (lt_div_iff₀ (Real.log_pos hL)).mpr
              have hh := Real.log_le_sub_one_of_pos (show 0 < Real.log level by linarith)
              linarith
            have hrReal : (2 : Real) < rank := hthreshold.trans_le hlarge
            have hr3 : 3 ≤ rank := by
              have hh : 2 < rank := by exact_mod_cast hrReal
              omega
            let k := rank - 2
            have hk : 1 ≤ k := by dsimp [k]; omega
            have hkr : k < rank := by dsimp [k]; omega
            have heq : rank = k + 2 := by dsimp [k]; omega
            have hstart : iwaniecAuxGStart (k + 1) ≤ s := by
              have hh := hs
              rw [heq, show k + 2 + 1 = (k + 1) + 2 by omega, iwaniecAuxGStart_add_two] at hh
              exact hh
            have hIH := ih k hkr hk level s hy hstart hsξ
            have hh := hsat.2 C k s hC.le hstart (by simpa only [← heq] using hlarge) hIH
            simpa only [← heq] using hh
          · let n := rank - 1
            have hn : 1 ≤ n := by dsimp [n]; omega
            have hnr : n < rank := by dsimp [n]; omega
            have heq : rank = n + 1 := by dsimp [n]; omega
            have hstart : iwaniecAuxGStart ((n + 1) + 1) ≤ s := by simpa only [← heq] using hs
            have hRange : (n : Real) + 1 ≤ 2 * Real.log level / Real.log (Real.log level) := by
              have hh := (lt_of_not_ge hlarge).le
              have hcast : (rank : Real) = (n : Real) + 1 := by exact_mod_cast heq
              rwa [hcast] at hh
            have hIH : ∀ y t : Real, 1 < y → iwaniecAuxGStart (n + 1) ≤ t → t ≤ iwaniecPaperXi y →
                (iwaniecPaperA n y t : Real) ≤ iwaniecPaperAMajorant C n y t := by
              intro y t hy ht htξ
              exact ih n hnr hn y t hy ht htξ
            have hh := hmid.2 C n s hC2 hn hstart hsξ hRange hIH
            simpa only [← heq] using hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAUniformCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem exists_iwaniecPaperA_uniform_count_bound :
    ∃ D : Real, 0 < D ∧ ∀ rank : Nat, 1 ≤ rank → ∀ level s : Real,
      1 < level → 2 ≤ s → (iwaniecPaperA rank level s : Real) ≤ D * level / Real.log level ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := exists_iwaniecPaperA_count_bound
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1 eventually_iwaniecAuxTau_le_four
  let Y := max Y₀ (Real.exp 1)
  let D := max (4 * C) (Real.log Y ^ 2)
  have hD : 0 < D := (mul_pos (by norm_num) hC).trans_le (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro rank hr level s hy hs
  have hL := Real.log_pos hy
  have hYpos : 0 < Y := (Real.exp_pos 1).trans_le (le_max_right _ _)
  by_cases hyY : level ≤ Y
  · have hlog := Real.log_le_log (by linarith : 0 < level) hyY
    have hsq : Real.log level ^ 2 ≤ Real.log Y ^ 2 := by nlinarith only [hL, hlog]
    have hLD : Real.log level ^ 2 ≤ D := hsq.trans (le_max_right _ _)
    have hbase := iwaniecPaperSupportCount_le_level rank (z := Real.exp (Real.log level / s)) hy
    apply hbase.trans
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    have hh := mul_le_mul_of_nonneg_right hLD (show 0 ≤ level by linarith)
    nlinarith only [hh]
  · have hYlevel : Y₀ ≤ level := (le_max_left _ _).trans (le_of_not_ge hyY)
    obtain ⟨_hy, hξ2, hTau⟩ := hY₀ level hYlevel
    let t := min s (iwaniecPaperXi level)
    have ht2 : 2 ≤ t := le_min hs hξ2
    have htξ : t ≤ iwaniecPaperXi level := min_le_right _ _
    have hts : t ≤ s := min_le_left _ _
    have hstart : iwaniecAuxGStart (rank + 1) ≤ t := by unfold iwaniecAuxGStart; split_ifs <;> linarith only [ht2]
    have hc := hcount rank hr level t hy hstart htξ
    have hmono := iwaniecPaperA_antitone_parameter rank hy (show 0 < t by linarith) hts
    have hcf : 0 ≤ (rank : Real) / ((rank : Real) + 1) := by positivity
    have hrf : (rank : Real) / ((rank : Real) + 1) ≤ 1 :=
      (div_le_one₀ (by positivity)).mpr (by linarith)
    have htau := hTau rank t ht2 htξ
    have hTau0 := (iwaniecAuxTau_pos rank level ht2).le
    have hfirst := (mul_le_mul_of_nonneg_right hrf hTau0).trans (by simpa only [one_mul] using htau)
    have hscaled := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfirst hC.le) (sq_nonneg (Real.log level))) (show 0 ≤ level by linarith)
    have hmain : iwaniecPaperAMajorant C rank level t ≤ (4 * C) * level / Real.log level ^ 2 := by
      convert hscaled using 1 <;> (try dsimp only [iwaniecPaperAMajorant, iwaniecAuxTau]) <;> ring
    have hCD := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left (4 * C) (Real.log Y ^ 2)) (show 0 ≤ level by linarith)) (sq_nonneg (Real.log level))
    exact (show (iwaniecPaperA rank level s : Real) ≤ iwaniecPaperA rank level t by exact_mod_cast hmono).trans
      (hc.trans (hmain.trans hCD))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecReferenceSupportErrorBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Quantitative error support on exactly the first card(Q) reference
primes, consuming the proved equality with the actual A-carrier. -/
theorem exists_iwaniecCubicShiftedErrorMass_log_sq_bound :
    ∃ D : Real, 0 < D ∧ ∀ (r y : Nat) (Q : Finset Nat), 0 < r →
      iwaniecStrictReferenceCutoff Q.card ^ 2 ≤ y →
      iwaniecCubicShiftedErrorMass r y Q ≤ D * (y : Real) / Real.log (y : Real) ^ 2 := by
  obtain ⟨D, hD, hcount⟩ := exists_iwaniecPaperA_uniform_count_bound
  refine ⟨D, hD, ?_⟩
  intro r y Q hr hy
  let z := iwaniecStrictReferenceCutoff Q.card
  have hz2 : 2 ≤ z := two_le_iwaniecStrictReferenceCutoff Q.card
  have hzy : z ≤ y := by
    have hzp : z ≤ z ^ 2 := by nlinarith only [hz2]
    exact hzp.trans hy
  have hy1 : (1 : Real) < y := by exact_mod_cast (show 1 < y by omega)
  have hz0 : (0 : Real) < z := by exact_mod_cast (show 0 < z by omega)
  have hz1 : (1 : Real) < z := by exact_mod_cast (show 1 < z by omega)
  have hpow : (z : Real) ^ 2 ≤ (y : Real) := by exact_mod_cast hy
  have hlog := Real.log_le_log (pow_pos hz0 2) hpow
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hs2 : 2 ≤ Real.log (y : Real) / Real.log (z : Real) := by
    apply (le_div_iff₀ (Real.log_pos hz1)).mpr
    linarith only [hlog]
  rw [iwaniecCubicShiftedErrorMass_eq_paperA hr Q hzy]
  exact hcount (2 * r - 1) (by omega) (y : Real) (Real.log (y : Real) / Real.log (z : Real)) hy1 hs2

/-- The support gain is consumed by the actual arbitrary-prime-state
interval inequality. Its main term remains the canonical reference tree. -/
theorem exists_iwaniecPrimeState_reference_error_bound :
    ∃ D : Real, 0 < D ∧ ∀ (r y lower length : Nat) (Q : Finset Nat), 0 < r →
      (∀ q ∈ Q, Nat.Prime q) → iwaniecStrictReferenceCutoff Q.card ^ 2 ≤ y →
      (length : Real) * ((iwaniecActualPrimeStateEuler Q / iwaniecReferencePrimePoolEuler Q.card) *
        iwaniecCubicWeightedMainExpansion r y (iwaniecReferencePrimePool Q.card)) -
        D * (y : Real) / Real.log (y : Real) ^ 2 ≤ (primeStateAvoidingIndices Q lower length).card := by
  obtain ⟨D, hD, herr⟩ := exists_iwaniecCubicShiftedErrorMass_log_sq_bound
  refine ⟨D, hD, ?_⟩
  intro r y lower length Q hr hprime hy
  have hbase := iwaniecCubic_reference_main_sub_errorMass_le_actualState (y := y) hr Q lower length hprime
  have herror := herr r y Q hr hy
  linarith only [hbase, herror]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStrictPoolReference -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Any strict real prime pool is exactly the first card(pool) primes.
The equality follows from nested cutoffs and equal cardinality, including
the empty pool; no replacement of a real cutoff by a floor is assumed. -/
theorem iwaniecStrictPrimePool_eq_reference_card (X : Real) :
    iwaniecStrictPrimePool X = iwaniecReferencePrimePool (iwaniecStrictPrimePool X).card := by
  let K := (iwaniecStrictPrimePool X).card
  by_cases h : X ≤ (iwaniecStrictReferenceCutoff K : Real)
  · apply Finset.eq_of_subset_of_card_le
    · rw [← iwaniecStrictPrimePool_referenceCutoff K]
      exact iwaniecStrictPrimePool_mono h
    · rw [iwaniecReferencePrimePool_card]
  · symm
    apply Finset.eq_of_subset_of_card_le
    · rw [← iwaniecStrictPrimePool_referenceCutoff K]
      exact iwaniecStrictPrimePool_mono (le_of_not_ge h)
    · rw [iwaniecReferencePrimePool_card]

theorem iwaniecStrictReferenceCutoff_card_le_add_one {X : Real} (hX : 1 ≤ X) :
    (iwaniecStrictReferenceCutoff (iwaniecStrictPrimePool X).card : Real) ≤ X + 1 := by
  let K := (iwaniecStrictPrimePool X).card
  by_cases hK : K = 0
  · change (iwaniecStrictReferenceCutoff K : Real) ≤ X + 1
    rw [iwaniecStrictReferenceCutoff, if_pos hK]
    norm_num
    linarith only [hX]
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    have hmem : iwaniecReferencePrimeCutoff K ∈ iwaniecReferencePrimePool K := by
      rw [iwaniecReferencePrimePool_eq_vaughanPrimePool hKpos]
      exact Nat.mem_primesLE.mpr ⟨le_rfl, Nat.prime_nth_prime (K - 1)⟩
    have hpool : iwaniecReferencePrimeCutoff K ∈ iwaniecStrictPrimePool X := by
      rw [iwaniecStrictPrimePool_eq_reference_card X]
      exact hmem
    have hlt := (mem_iwaniecStrictPrimePool.mp hpool).2
    change (iwaniecStrictReferenceCutoff K : Real) ≤ X + 1
    rw [iwaniecStrictReferenceCutoff, if_neg hK, Nat.cast_add, Nat.cast_one]
    linarith only [hlt]

theorem iwaniecStrictPrimePool_euler_ratio (X : Real) :
    iwaniecActualPrimeStateEuler (iwaniecStrictPrimePool X) /
      iwaniecReferencePrimePoolEuler (iwaniecStrictPrimePool X).card = 1 := by
  have heq : iwaniecActualPrimeStateEuler (iwaniecStrictPrimePool X) =
      iwaniecReferencePrimePoolEuler (iwaniecStrictPrimePool X).card := by
    rw [iwaniecActualPrimeStateEuler_eq_actualProduct]
    unfold iwaniecReferencePrimePoolEuler iwaniecShiftedSubsetEuler
    rw [← iwaniecStrictPrimePool_eq_reference_card X]
  rw [heq, div_self (iwaniecReferencePrimePoolEuler_pos _).ne']

/-- The current logarithmic-square support error on the literal strict
real pool. The reference Euler ratio is cancelled only after its exact
identity has been proved for this pool. -/
theorem exists_iwaniecStrictPrimePool_interval_error_bound :
    ∃ D : Real, 0 < D ∧ ∀ (r y lower length : Nat) (X : Real), 0 < r →
      iwaniecStrictReferenceCutoff (iwaniecStrictPrimePool X).card ^ 2 ≤ y →
      (length : Real) * iwaniecCubicWeightedMainExpansion r y (iwaniecStrictPrimePool X) -
        D * (y : Real) / Real.log (y : Real) ^ 2 ≤
          (primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower length).card := by
  obtain ⟨D, hD, hbound⟩ := exists_iwaniecPrimeState_reference_error_bound
  refine ⟨D, hD, ?_⟩
  intro r y lower length X hr hsq
  have hprime : ∀ p ∈ iwaniecStrictPrimePool X, Nat.Prime p :=
    fun p hp => (mem_iwaniecStrictPrimePool.mp hp).1
  have hh := hbound r y lower length (iwaniecStrictPrimePool X) hr hprime hsq
  rw [iwaniecStrictPrimePool_euler_ratio X, one_mul,
    ← iwaniecStrictPrimePool_eq_reference_card X] at hh
  exact hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanSmallPoolLower -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem vaughanSieveCutoff_one_le {A level : Real}
    (hA : 1 ≤ A) (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    1 ≤ vaughanSieveCutoff A level := by
  rw [vaughanSieveCutoff_eq_exp A (zero_lt_one.trans hy)]
  have harg : 2 ≤ Real.log level / 2 - A := by linarith only [hA, hlog]
  have hh := Real.add_one_le_exp (Real.log level / 2 - A)
  linarith only [harg, hh]

theorem vaughanSieveCutoff_add_one_le_sqrt {A level : Real}
    (hA : 1 ≤ A) (hy : 1 < level) (hlog : 6 * A ≤ Real.log level) :
    vaughanSieveCutoff A level + 1 ≤ Real.sqrt level := by
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans hy)
  have hy4 : (4 : Real) ≤ level := by linarith only [hA, hlog, hlogle]
  have hroot := Real.sqrt_le_sqrt hy4
  norm_num at hroot
  have hExp : (2 : Real) ≤ Real.exp A :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hA)
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2) hExp
  have hdecay : Real.exp (-A) ≤ (1 / 2 : Real) := by
    rw [Real.exp_neg]
    simpa only [one_div] using hinv
  have hscaled := mul_le_mul_of_nonneg_left hdecay (Real.sqrt_nonneg level)
  unfold vaughanSieveCutoff
  nlinarith only [hscaled, hroot]

theorem vaughanSieve_reference_square {A : Real} {level : Nat}
    (hA : 1 ≤ A) (hy : 1 < (level : Real)) (hlog : 6 * A ≤ Real.log (level : Real)) :
    iwaniecStrictReferenceCutoff (iwaniecStrictPrimePool (vaughanSieveCutoff A level)).card ^ 2 ≤ level := by
  let Z := iwaniecStrictReferenceCutoff (iwaniecStrictPrimePool (vaughanSieveCutoff A level)).card
  have hZ := iwaniecStrictReferenceCutoff_card_le_add_one
    (vaughanSieveCutoff_one_le hA hy hlog)
  have hroot := hZ.trans (vaughanSieveCutoff_add_one_le_sqrt hA hy hlog)
  have hsq := pow_le_pow_left₀ (show (0 : Real) ≤ Z by positivity) hroot 2
  have hlevel0 : (0 : Real) ≤ level := by positivity
  rw [Real.sq_sqrt hlevel0] at hsq
  exact_mod_cast hsq

/-- Vaughan's small-prime pool main term, before the interval support
error. The coefficient 3A retains one unit of A for each later loss. -/
theorem exists_vaughanSieve_main_lower :
    ∃ A₀ Y : Real, 1 ≤ A₀ ∧ 1 < Y ∧ ∀ (A : Real) (level : Nat),
      A₀ ≤ A → Y ≤ (level : Real) → 6 * A ≤ Real.log (level : Real) →
      3 * A / Real.log (level : Real) ^ 2 <
        iwaniecCubicWeightedMainExpansion
          ((iwaniecStrictPrimePool (vaughanSieveCutoff A level)).card + 1) level
          (iwaniecStrictPrimePool (vaughanSieveCutoff A level)) := by
  obtain ⟨B, Y, hB, hY, hmain⟩ := exists_iwaniecCubicMain_uniform_small_parameter
  let A₀ := max 1 B
  refine ⟨A₀, Y, le_max_left _ _, hY, ?_⟩
  intro A level hA hlevel hlog
  have hA0 : 0 ≤ A := by linarith only [(le_max_left (1 : Real) B).trans hA]
  have hy := hY.trans_le hlevel
  have hδ := vaughanSieveDelta_bounds hA0 hy hlog
  have hm := hmain level (vaughanSieveDelta A level) hlevel hδ.1 hδ.2
  rw [vaughanSieve_cutoff_transport hy hlog] at hm
  have hL := Real.log_pos hy
  have hdelta := div_le_div_of_nonneg_right (vaughanSieveDelta_lower hA0 hy hlog) hL.le
  have hdelta' : 4 * A / Real.log (level : Real) ^ 2 ≤
      vaughanSieveDelta A level / Real.log (level : Real) := by
    convert hdelta using 1 <;> ring
  have hBA : B / Real.log (level : Real) ^ 2 ≤ A / Real.log (level : Real) ^ 2 :=
    div_le_div_of_nonneg_right ((le_max_right (1 : Real) B).trans hA) (sq_nonneg (Real.log (level : Real)))
  have hpaid : 3 * A / Real.log (level : Real) ^ 2 ≤
      vaughanSieveDelta A level / Real.log (level : Real) - B / Real.log (level : Real) ^ 2 := by
    calc
      _ = 4 * A / Real.log (level : Real) ^ 2 - A / Real.log (level : Real) ^ 2 := by ring
      _ ≤ _ := sub_le_sub hdelta' hBA
  exact hpaid.trans_lt hm

/-- The actual S in Vaughan (10), on the literal strict real cutoff.
The current D*h/log^2(h) support error has been consumed, giving a
coefficient 2A lower bound uniform in the interval origin. -/
theorem exists_vaughanSieve_smallPool_count_lower :
    ∃ A₀ Y : Real, 1 ≤ A₀ ∧ 1 < Y ∧ ∀ (A : Real) (level lower : Nat),
      A₀ ≤ A → Y ≤ (level : Real) → 6 * A ≤ Real.log (level : Real) →
      2 * A * (level : Real) / Real.log (level : Real) ^ 2 <
        (primeStateAvoidingIndices (iwaniecStrictPrimePool (vaughanSieveCutoff A level)) lower level).card := by
  obtain ⟨A₁, Y, hA₁, hY, hmain⟩ := exists_vaughanSieve_main_lower
  obtain ⟨D, hD, herror⟩ := exists_iwaniecStrictPrimePool_interval_error_bound
  let A₀ := max A₁ (D + 1)
  refine ⟨A₀, Y, hA₁.trans (le_max_left _ _), hY, ?_⟩
  intro A level lower hA hlevel hlog
  have hA₁A : A₁ ≤ A := (le_max_left _ _).trans hA
  have hDA : D ≤ A := by linarith only [(le_max_right A₁ (D + 1)).trans hA]
  have hmain' := hmain A level hA₁A hlevel hlog
  have hy := hY.trans_le hlevel
  have hlevel0 : (0 : Real) < level := zero_lt_one.trans hy
  have hscaled := mul_lt_mul_of_pos_left hmain' hlevel0
  have hscaled' : 3 * A * (level : Real) / Real.log (level : Real) ^ 2 <
      (level : Real) * iwaniecCubicWeightedMainExpansion
        ((iwaniecStrictPrimePool (vaughanSieveCutoff A level)).card + 1) level
        (iwaniecStrictPrimePool (vaughanSieveCutoff A level)) := by
    convert hscaled using 1 <;> ring
  have hDterm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hDA hlevel0.le) (sq_nonneg (Real.log (level : Real)))
  have herr := herror ((iwaniecStrictPrimePool (vaughanSieveCutoff A level)).card + 1)
    level lower level (vaughanSieveCutoff A level) (by omega)
    (vaughanSieve_reference_square (hA₁.trans hA₁A) hy hlog)
  have hbudget : 2 * A * (level : Real) / Real.log (level : Real) ^ 2 ≤
      3 * A * (level : Real) / Real.log (level : Real) ^ 2 -
        D * (level : Real) / Real.log (level : Real) ^ 2 := by
    calc
      _ = 3 * A * (level : Real) / Real.log (level : Real) ^ 2 -
          A * (level : Real) / Real.log (level : Real) ^ 2 := by ring
      _ ≤ _ := sub_le_sub_left hDterm _
  exact hbudget.trans_lt ((sub_lt_sub_right hscaled'
    (D * (level : Real) / Real.log (level : Real) ^ 2)).trans_le herr)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanRealCutoffComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def primeStateRealLargePart (Q : Finset Nat) (X : Real) : Finset Nat :=
  Q.filter fun q => X ≤ (q : Real)

def primeStateRealLargeKilledIndices
    (Q : Finset Nat) (X : Real) (lower length : Nat) : Finset Nat :=
  (primeStateRealLargePart Q X).biUnion fun q =>
    fixedProgressionKilledIndicesRange 1 0 lower length q

theorem primeStateAvoiding_strictPool_subset_full_union_realLargeKilled
    (Q : Finset Nat) (X : Real) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower length ⊆
      primeStateAvoidingIndices Q lower length ∪
        primeStateRealLargeKilledIndices Q X lower length := by
  classical
  intro index hindex
  have hindexData := Finset.mem_filter.mp hindex
  by_cases hfull : ∀ q ∈ Q, ¬q ∣ lower + 1 + index
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hindexData.1, hfull⟩)
  · apply Finset.mem_union_right
    rw [primeStateRealLargeKilledIndices, Finset.mem_biUnion]
    push Not at hfull
    obtain ⟨q, hq, hqDvd⟩ := hfull
    have hqLarge : X ≤ (q : Real) := by
      by_contra hnotLarge
      have hqPool : q ∈ iwaniecStrictPrimePool X :=
        mem_iwaniecStrictPrimePool.mpr ⟨hprime q hq, lt_of_not_ge hnotLarge⟩
      exact hindexData.2 q hqPool hqDvd
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, hqLarge⟩, ?_⟩
    apply Finset.mem_filter.mpr
    rw [fixedProgressionCandidate_one_zero]
    exact ⟨hindexData.1, hqDvd⟩

theorem primeStateRealLargeKilledIndices_card_le_sum
    {Q : Finset Nat} {X : Real} {lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (primeStateRealLargeKilledIndices Q X lower length).card ≤
      ∑ q ∈ primeStateRealLargePart Q X, (length / q + 1) := by
  unfold primeStateRealLargeKilledIndices
  calc
    _ ≤ ∑ q ∈ primeStateRealLargePart Q X,
        (fixedProgressionKilledIndicesRange 1 0 lower length q).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have hqData := Finset.mem_filter.mp hq
      exact fixedProgressionKilledIndicesRange_card_le
        (hprime q hqData.1) (hprime q hqData.1).not_dvd_one

/-- The exact real-cutoff loss in Vaughan (11). Every remaining prime
is at least X because the comparison pool contains precisely p<X. -/
theorem primeStateRealLargeKilledIndices_card_bound
    {Q : Finset Nat} {X : Real} {lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hX : 0 < X) :
    ((primeStateRealLargeKilledIndices Q X lower length).card : Real) ≤
      (Q.card : Real) * ((length : Real) / X + 1) := by
  have hsumNat := primeStateRealLargeKilledIndices_card_le_sum
    (Q := Q) (X := X) (lower := lower) (length := length) hprime
  have hsum : ((primeStateRealLargeKilledIndices Q X lower length).card : Real) ≤
      ∑ q ∈ primeStateRealLargePart Q X, ((length / q + 1 : Nat) : Real) := by
    exact_mod_cast hsumNat
  calc
    _ ≤ ∑ q ∈ primeStateRealLargePart Q X, ((length / q + 1 : Nat) : Real) := hsum
    _ ≤ ∑ _q ∈ primeStateRealLargePart Q X, ((length : Real) / X + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqData := Finset.mem_filter.mp hq
      have hqPrime := hprime q hqData.1
      have hqPos : (0 : Real) < q := by exact_mod_cast hqPrime.pos
      have hmulNat := Nat.div_mul_le_self length q
      have hmul : ((length / q : Nat) : Real) * (q : Real) ≤ (length : Real) := by
        exact_mod_cast hmulNat
      have hdiv : ((length / q : Nat) : Real) ≤ (length : Real) / (q : Real) :=
        (le_div_iff₀ hqPos).mpr hmul
      have hanti := div_le_div_of_nonneg_left (Nat.cast_nonneg length) hX hqData.2
      norm_num only [Nat.cast_add, Nat.cast_one]
      linarith only [hdiv, hanti]
    _ = ((primeStateRealLargePart Q X).card : Real) * ((length : Real) / X + 1) := by simp <;> ring
    _ ≤ _ := by
      have hcard : (primeStateRealLargePart Q X).card ≤ Q.card :=
        Finset.card_le_card (Finset.filter_subset (fun q : Nat => X ≤ (q : Real)) Q)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Vaughan equation (11), with the literal strict real cutoff and its
closed complementary endpoint p>=X. -/
theorem primeStateAvoiding_full_realCutoff_lower
    {Q : Finset Nat} {X : Real} {lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hX : 0 < X) :
    ((primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower length).card : Real) -
        (Q.card : Real) * ((length : Real) / X + 1) ≤
      ((primeStateAvoidingIndices Q lower length).card : Real) := by
  have hsubset := primeStateAvoiding_strictPool_subset_full_union_realLargeKilled
    Q X lower length hprime
  have hcardSubset := Finset.card_le_card hsubset
  have hunion := Finset.card_union_le
    (primeStateAvoidingIndices Q lower length)
    (primeStateRealLargeKilledIndices Q X lower length)
  have hbad := primeStateRealLargeKilledIndices_card_bound
    (Q := Q) (X := X) (lower := lower) (length := length) hprime hX
  have hnat : (primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower length).card ≤
      (primeStateAvoidingIndices Q lower length).card +
        (primeStateRealLargeKilledIndices Q X lower length).card :=
    hcardSubset.trans hunion
  have hreal : ((primeStateAvoidingIndices (iwaniecStrictPrimePool X) lower length).card : Real) ≤
      (primeStateAvoidingIndices Q lower length).card +
        (primeStateRealLargeKilledIndices Q X lower length).card := by exact_mod_cast hnat
  linarith only [hreal, hbad]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanIntervalScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Vaughan (1977), equation (6), before taking the integer part. -/
def vaughanIntervalScale (A : Real) (rank : Nat) : Real :=
  Real.exp (2 * A) * (rank : Real) ^ 2 * Real.log (2 * (rank : Real)) ^ 4

def vaughanIntervalLength (A : Real) (rank : Nat) : Nat :=
  Nat.floor (vaughanIntervalScale A rank)

def vaughanRankThreshold (A : Real) : Nat := Nat.ceil (Real.exp (3 * A + 2))

theorem vaughanIntervalScale_nonneg (A : Real) (rank : Nat) :
    0 ≤ vaughanIntervalScale A rank := by unfold vaughanIntervalScale; positivity

theorem vaughanIntervalLength_upper (A : Real) (rank : Nat) :
    (vaughanIntervalLength A rank : Real) ≤ vaughanIntervalScale A rank :=
  Nat.floor_le (vaughanIntervalScale_nonneg A rank)

theorem vaughanIntervalLength_half_lower {A : Real} {rank : Nat}
    (hscale : 2 ≤ vaughanIntervalScale A rank) :
    vaughanIntervalScale A rank / 2 ≤ (vaughanIntervalLength A rank : Real) := by
  have hfloor := (Nat.sub_one_lt_floor (vaughanIntervalScale A rank)).le
  exact (show vaughanIntervalScale A rank / 2 ≤ vaughanIntervalScale A rank - 1 by
    linarith only [hscale]).trans hfloor

theorem vaughanIntervalLength_pos {A : Real} {rank : Nat}
    (hscale : 2 ≤ vaughanIntervalScale A rank) : 0 < vaughanIntervalLength A rank := by
  have hh := vaughanIntervalLength_half_lower hscale
  have hreal : (1 : Real) ≤ vaughanIntervalLength A rank := by linarith only [hh, hscale]
  exact_mod_cast (show (0 : Nat) < vaughanIntervalLength A rank by exact_mod_cast hreal)

theorem vaughanIntervalScale_log {A : Real} {rank : Nat} (hr : 0 < rank)
    (hu : 0 < Real.log (2 * (rank : Real))) :
    Real.log (vaughanIntervalScale A rank) =
      2 * A + 2 * Real.log (rank : Real) + 4 * Real.log (Real.log (2 * (rank : Real))) := by
  have hrR : (0 : Real) < rank := by exact_mod_cast hr
  unfold vaughanIntervalScale
  rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 hrR.ne')) (pow_ne_zero 4 hu.ne'),
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 hrR.ne'),
    Real.log_exp, Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]

theorem vaughanRankThreshold_data {A : Real} (hA : 192 ≤ A) {rank : Nat}
    (hr : vaughanRankThreshold A ≤ rank) :
    0 < rank ∧ 2 ≤ Real.log (2 * (rank : Real)) ∧
      3 * A + 1 ≤ Real.log (rank : Real) ∧ 2 ≤ vaughanIntervalScale A rank := by
  have hx := Nat.le_ceil (Real.exp (3 * A + 2))
  have hcast : ((vaughanRankThreshold A : Nat) : Real) ≤ rank := by exact_mod_cast hr
  have hxr : Real.exp (3 * A + 2) ≤ (rank : Real) := hx.trans hcast
  have hrR : (0 : Real) < rank := (Real.exp_pos _).trans_le hxr
  have hrNat : 0 < rank := by exact_mod_cast hrR
  have hlogr := Real.log_le_log (Real.exp_pos _) hxr
  rw [Real.log_exp] at hlogr
  have huEq : Real.log (2 * (rank : Real)) = Real.log 2 + Real.log (rank : Real) := by
    rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hrR.ne']
  have hu : 2 ≤ Real.log (2 * (rank : Real)) := by
    rw [huEq]
    linarith [iwaniec_half_le_log_two]
  have he : (2 : Real) ≤ Real.exp (2 * A) := by
    have hh := Real.add_one_le_exp (2 * A)
    linarith only [hA, hh]
  have hrSq : (1 : Real) ≤ (rank : Real) ^ 2 := one_le_pow₀ (by exact_mod_cast hrNat)
  have huPow : (1 : Real) ≤ Real.log (2 * (rank : Real)) ^ 4 := one_le_pow₀ (by linarith [hu])
  have hp := mul_le_mul he hrSq (by norm_num : (0 : Real) ≤ 1) (Real.exp_pos _).le
  have hscale := mul_le_mul hp huPow (by norm_num : (0 : Real) ≤ 1)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg (rank : Real)))
  refine ⟨hrNat, hu, ?_, ?_⟩
  · linarith only [hlogr]
  · norm_num only [mul_one] at hscale
    simpa only [vaughanIntervalScale] using hscale

theorem vaughanIntervalLength_log_bounds {A : Real} (hA : 192 ≤ A) {rank : Nat}
    (hr : vaughanRankThreshold A ≤ rank) :
    6 * A ≤ Real.log (vaughanIntervalLength A rank : Real) ∧
      Real.log (vaughanIntervalLength A rank : Real) ≤ 8 * Real.log (2 * (rank : Real)) := by
  obtain ⟨hr0, hu2, hlogr, hscale⟩ := vaughanRankThreshold_data hA hr
  let H := vaughanIntervalScale A rank
  let h := vaughanIntervalLength A rank
  let u := Real.log (2 * (rank : Real))
  have hH : 0 < H := by dsimp [H, vaughanIntervalScale]; positivity
  have hh : 0 < (h : Real) := by exact_mod_cast vaughanIntervalLength_pos hscale
  have hhalf : H / 2 ≤ (h : Real) := vaughanIntervalLength_half_lower hscale
  have hupper : (h : Real) ≤ H := vaughanIntervalLength_upper A rank
  have hloglow := Real.log_le_log (by positivity : 0 < H / 2) hhalf
  have hlogup := Real.log_le_log hh hupper
  have hu0 : 0 < u := by dsimp [u]; linarith only [hu2]
  have hlogH := vaughanIntervalScale_log (A := A) (rank := rank) hr0 hu0
  have hlogrU : Real.log (rank : Real) ≤ u := by
    dsimp [u]
    exact Real.log_le_log (by exact_mod_cast hr0) (by exact_mod_cast (show rank ≤ 2 * rank by omega))
  have hlogu : Real.log u ≤ u := by
    have hh' := Real.log_le_sub_one_of_pos (by linarith only [hu2] : 0 < u)
    linarith only [hh']
  have hlogtwo : Real.log 2 ≤ 1 := by
    have hh' := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    linarith only [hh']
  rw [Real.log_div hH.ne' (by norm_num : (2 : Real) ≠ 0), hlogH] at hloglow
  rw [hlogH] at hlogup
  dsimp only [h, u] at hloglow hlogup ⊢
  constructor
  · have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by dsimp [u]; linarith)
    linarith only [hA, hloglow, hlogr, hlogu0, hlogtwo]
  · linarith only [hA, hlogup, hlogr, hlogrU, hlogu]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanEquationElevenAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem vaughanSieveCutoff_rank_ratio {A : Real} (hA : 192 ≤ A) {rank : Nat}
    (hr : vaughanRankThreshold A ≤ rank) :
    (rank : Real) / vaughanSieveCutoff A (vaughanIntervalLength A rank : Real) ≤
      2 / Real.log (2 * (rank : Real)) ^ 2 := by
  obtain ⟨hr0, hu2, _hlogr, hscale⟩ := vaughanRankThreshold_data hA hr
  let H := vaughanIntervalScale A rank
  let h := vaughanIntervalLength A rank
  let u := Real.log (2 * (rank : Real))
  let X := vaughanSieveCutoff A (h : Real)
  have hrR : (0 : Real) < rank := by exact_mod_cast hr0
  have hu : 0 < u := by dsimp [u]; linarith only [hu2]
  have hh : (0 : Real) < h := by exact_mod_cast vaughanIntervalLength_pos hscale
  have hX : 0 < X := vaughanSieveCutoff_pos A hh
  have hhalf : H / 2 ≤ (h : Real) := vaughanIntervalLength_half_lower hscale
  have hcancel : Real.exp (2 * A) * Real.exp (-2 * A) = 1 := by
    rw [← Real.exp_add]
    simp
  have hscaleCancel : H / 2 * Real.exp (-2 * A) = (rank : Real) ^ 2 * u ^ 4 / 2 := by
    dsimp [H, u, vaughanIntervalScale]
    calc
      _ = (Real.exp (2 * A) * Real.exp (-2 * A)) *
          ((rank : Real) ^ 2 * Real.log (2 * (rank : Real)) ^ 4 / 2) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hcutSq : X ^ 2 = (h : Real) * Real.exp (-2 * A) := by
    dsimp [X, vaughanSieveCutoff]
    rw [mul_pow, Real.sq_sqrt hh.le]
    have he : Real.exp (-A) ^ 2 = Real.exp (-2 * A) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [he]
  have hscaled := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (-2 * A)).le
  have hxLower : (rank : Real) ^ 2 * u ^ 4 / 2 ≤ X ^ 2 := by
    rw [← hscaleCancel, hcutSq]
    exact hscaled
  change (rank : Real) / X ≤ 2 / u ^ 2
  apply le_of_sq_le_sq _ (by positivity)
  field_simp [hX.ne', hu.ne']
  nlinarith only [hxLower, sq_nonneg X]

theorem vaughanEquationEleven_raw_loss {A : Real} (hA : 192 ≤ A) {rank : Nat}
    (hr : vaughanRankThreshold A ≤ rank) :
    (rank : Real) *
        ((vaughanIntervalLength A rank : Real) /
          vaughanSieveCutoff A (vaughanIntervalLength A rank : Real) + 1) ≤
      3 * (vaughanIntervalLength A rank : Real) /
        Real.log (2 * (rank : Real)) ^ 2 := by
  obtain ⟨hr0, hu2, _hlogr, hscale⟩ := vaughanRankThreshold_data hA hr
  let H := vaughanIntervalScale A rank
  let h := vaughanIntervalLength A rank
  let u := Real.log (2 * (rank : Real))
  have hrR : (1 : Real) ≤ rank := by exact_mod_cast (show 1 ≤ rank by omega)
  have hu : 0 < u := by dsimp [u]; linarith only [hu2]
  have hh : (0 : Real) < h := by exact_mod_cast vaughanIntervalLength_pos hscale
  have hhalf : H / 2 ≤ (h : Real) := vaughanIntervalLength_half_lower hscale
  have hratio := vaughanSieveCutoff_rank_ratio hA hr
  have hfirst0 := mul_le_mul_of_nonneg_right hratio hh.le
  have hfirst : (rank : Real) * ((h : Real) / vaughanSieveCutoff A (h : Real)) ≤
      2 * (h : Real) / u ^ 2 := by
    convert hfirst0 using 1 <;> (try dsimp [u]) <;> ring
  have he : (2 : Real) ≤ Real.exp (2 * A) := by
    have he0 := Real.add_one_le_exp (2 * A)
    linarith only [hA, he0]
  have huSq : (1 : Real) ≤ u ^ 2 := one_le_pow₀ (by linarith only [hu2])
  have hrU : (1 : Real) ≤ (rank : Real) * u ^ 2 := by
    simpa only [one_mul] using mul_le_mul hrR huSq (by norm_num : (0 : Real) ≤ 1) (Nat.cast_nonneg rank)
  have hcoeff : (2 : Real) ≤ Real.exp (2 * A) * (rank : Real) * u ^ 2 := by
    have hh' := mul_le_mul_of_nonneg_left hrU (Real.exp_pos (2 * A)).le
    exact he.trans (by simpa only [mul_assoc, mul_one] using hh')
  have hprod := mul_le_mul_of_nonneg_right hcoeff
    (mul_nonneg (Nat.cast_nonneg rank) (sq_nonneg u))
  have hsmall : (rank : Real) * u ^ 2 ≤ H / 2 := by
    dsimp [H, u, vaughanIntervalScale]
    nlinarith only [hprod]
  have hsecond : (rank : Real) ≤ (h : Real) / u ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
    exact hsmall.trans hhalf
  calc
    _ = (rank : Real) * ((h : Real) / vaughanSieveCutoff A (h : Real)) + (rank : Real) := by ring
    _ ≤ 2 * (h : Real) / u ^ 2 + (h : Real) / u ^ 2 := add_le_add hfirst hsecond
    _ = _ := by dsimp [h, u]; ring

/-- Vaughan's equation-(11) loss is absorbed by one unit of the A
coefficient in the proved small-pool lower bound. -/
theorem vaughanEquationEleven_loss_absorbed {A : Real} (hA : 192 ≤ A) {rank : Nat}
    (hr : vaughanRankThreshold A ≤ rank) :
    (rank : Real) *
        ((vaughanIntervalLength A rank : Real) /
          vaughanSieveCutoff A (vaughanIntervalLength A rank : Real) + 1) ≤
      A * (vaughanIntervalLength A rank : Real) /
        Real.log (vaughanIntervalLength A rank : Real) ^ 2 := by
  have hraw := vaughanEquationEleven_raw_loss hA hr
  obtain ⟨hloglow, hlogup⟩ := vaughanIntervalLength_log_bounds hA hr
  obtain ⟨_hr0, hu2, _hlogr, hscale⟩ := vaughanRankThreshold_data hA hr
  let h := vaughanIntervalLength A rank
  let u := Real.log (2 * (rank : Real))
  let L := Real.log (h : Real)
  have hh : (0 : Real) < h := by exact_mod_cast vaughanIntervalLength_pos hscale
  have hu : 0 < u := by dsimp [u]; linarith only [hu2]
  have hL : 0 < L := by dsimp [L]; linarith only [hA, hloglow]
  have hsq := pow_le_pow_left₀ hL.le hlogup 2
  have hsq' : L ^ 2 ≤ 64 * u ^ 2 := by
    convert hsq using 1 <;> dsimp [L, u] <;> ring
  have hfirst := mul_le_mul_of_nonneg_left hsq' (show 0 ≤ 3 * (h : Real) by positivity)
  have hcoef := mul_le_mul_of_nonneg_right hA
    (mul_nonneg (show (0 : Real) ≤ h by positivity) (sq_nonneg u))
  have hcross : (3 * (h : Real)) * L ^ 2 ≤ (A * (h : Real)) * u ^ 2 := by
    calc
      _ ≤ (3 * (h : Real)) * (64 * u ^ 2) := hfirst
      _ = 192 * ((h : Real) * u ^ 2) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using hcoef
  have hnormal : 3 * (h : Real) / u ^ 2 ≤ A * (h : Real) / L ^ 2 := by
    exact (div_le_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos hL)).mpr hcross
  exact hraw.trans (by simpa only [h, u, L] using hnormal)

end

end Erdos1212Kernel
end
