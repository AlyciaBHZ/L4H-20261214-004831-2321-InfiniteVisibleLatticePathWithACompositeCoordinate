import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part001
import Erdos1212Kernel.Part005
import Erdos1212Kernel.Part006
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Erdos1212Kernel.IwaniecCubicStopDecomposition -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- A stopped node of the literal cubic lower tree is exactly either the
`2r` terminal cut or an odd-depth prefix whose next even factor violates the
cubic product threshold. -/
theorem iwaniecCubic_not_select_iff
    (r y : Nat) (selected : List Nat) (factor : Nat) :
    ¬(selected.length + 1 < 2 * r ∧
        (Even selected.length ∨
          iwaniecCubicEvenRestriction y selected factor)) ↔
      2 * r ≤ selected.length + 1 ∨
        (Odd selected.length ∧
          y ≤ factor ^ 3 * selected.prod) := by
  constructor
  · intro hstop
    by_cases hdepth : selected.length + 1 < 2 * r
    · right
      have hnotChoice :
          ¬(Even selected.length ∨
            iwaniecCubicEvenRestriction y selected factor) := by
        intro hchoice
        exact hstop ⟨hdepth, hchoice⟩
      have hnotEven : ¬Even selected.length := fun heven =>
        hnotChoice (Or.inl heven)
      have hodd : Odd selected.length :=
        Nat.not_even_iff_odd.mp hnotEven
      have hnotRestriction :
          ¬iwaniecCubicEvenRestriction y selected factor := fun hrule =>
        hnotChoice (Or.inr hrule)
      have hproduct : y ≤ factor ^ 3 * selected.prod := by
        by_contra hnot
        apply hnotRestriction
        simp [iwaniecCubicEvenRestriction]
        omega
      exact ⟨hodd, hproduct⟩
    · left
      omega
  · intro hstop hselect
    rcases hstop with hdepth | ⟨hodd, hproduct⟩
    · omega
    · rcases hselect.2 with heven | hrule
      · exact (Nat.not_even_iff_odd.mpr hodd) heven
      · have hlt : factor ^ 3 * selected.prod < y := by
          simpa [iwaniecCubicEvenRestriction] using hrule
        omega

theorem iwaniecCubic_select_iff
    (r y : Nat) (selected : List Nat) (factor : Nat) :
    selected.length + 1 < 2 * r ∧
        (Even selected.length ∨
          iwaniecCubicEvenRestriction y selected factor) ↔
      selected.length + 1 < 2 * r ∧
        (Even selected.length ∨
          factor ^ 3 * selected.prod < y) := by
  simp [iwaniecCubicEvenRestriction]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicStoppedMassSplit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Positive mass charged specifically to the terminal `2r` cut. -/
def iwaniecCubicTerminalMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) : List α → List α → Real
  | _selected, [] => 0
  | selected, factor :: tail =>
      let skipped := iwaniecCubicTerminalMass r evenRestriction
        factorWeight selected tail
      if hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        skipped + |factorWeight factor| *
          iwaniecCubicTerminalMass r evenRestriction factorWeight
            (selected ++ [factor]) tail
      else if 2 * r ≤ selected.length + 1 then
        skipped + |factorWeight factor| *
          |iwaniecListEulerProduct factorWeight tail|
      else
        skipped

/-- Positive mass charged to a cubic failure while depth remains available. -/
def iwaniecCubicThresholdMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) : List α → List α → Real
  | _selected, [] => 0
  | selected, factor :: tail =>
      let skipped := iwaniecCubicThresholdMass r evenRestriction
        factorWeight selected tail
      if hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        skipped + |factorWeight factor| *
          iwaniecCubicThresholdMass r evenRestriction factorWeight
            (selected ++ [factor]) tail
      else if 2 * r ≤ selected.length + 1 then
        skipped
      else
        skipped + |factorWeight factor| *
          |iwaniecListEulerProduct factorWeight tail|

theorem iwaniecWeightedStoppedMass_eq_terminal_add_threshold
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    iwaniecWeightedStoppedMass r evenRestriction factorWeight selected tail =
      iwaniecCubicTerminalMass r evenRestriction factorWeight selected tail +
        iwaniecCubicThresholdMass r evenRestriction factorWeight selected tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecWeightedStoppedMass, iwaniecCubicTerminalMass,
        iwaniecCubicThresholdMass]
  | cons factor tail ih =>
      rw [iwaniecWeightedStoppedMass, iwaniecCubicTerminalMass,
        iwaniecCubicThresholdMass]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect, dif_pos hselect, dif_pos hselect]
        rw [ih selected, ih (selected ++ [factor])]
        ring
      · rw [if_neg hselect, dif_neg hselect, dif_neg hselect]
        by_cases hdepth : 2 * r ≤ selected.length + 1
        · rw [if_pos hdepth, if_pos hdepth]
          rw [ih selected]
          ring
        · rw [if_neg hdepth, if_neg hdepth]
          rw [ih selected]
          ring

theorem iwaniecCubicTerminalMass_nonneg
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    0 ≤ iwaniecCubicTerminalMass r evenRestriction factorWeight selected tail := by
  induction tail generalizing selected with
  | nil => simp [iwaniecCubicTerminalMass]
  | cons factor tail ih =>
      rw [iwaniecCubicTerminalMass]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [dif_pos hselect]
        exact add_nonneg (ih selected)
          (mul_nonneg (abs_nonneg _) (ih (selected ++ [factor])))
      · rw [dif_neg hselect]
        by_cases hdepth : 2 * r ≤ selected.length + 1
        · rw [if_pos hdepth]
          exact add_nonneg (ih selected)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        · rw [if_neg hdepth]
          exact ih selected

theorem iwaniecCubicThresholdMass_nonneg
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    0 ≤ iwaniecCubicThresholdMass r evenRestriction factorWeight selected tail := by
  induction tail generalizing selected with
  | nil => simp [iwaniecCubicThresholdMass]
  | cons factor tail ih =>
      rw [iwaniecCubicThresholdMass]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [dif_pos hselect]
        exact add_nonneg (ih selected)
          (mul_nonneg (abs_nonneg _) (ih (selected ++ [factor])))
      · rw [dif_neg hselect]
        by_cases hdepth : 2 * r ≤ selected.length + 1
        · rw [if_pos hdepth]
          exact ih selected
        · rw [if_neg hdepth]
          exact add_nonneg (ih selected)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- If the remaining finite pool cannot reach depth `2r`, terminal mass is
identically zero. -/
theorem iwaniecCubicTerminalMass_eq_zero_of_totalDepth
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α)
    (hdepth : selected.length + tail.length < 2 * r) :
    iwaniecCubicTerminalMass r evenRestriction factorWeight selected tail = 0 := by
  induction tail generalizing selected with
  | nil => simp [iwaniecCubicTerminalMass]
  | cons factor tail ih =>
      simp only [List.length_cons] at hdepth
      rw [iwaniecCubicTerminalMass]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [dif_pos hselect]
        rw [ih selected (by omega)]
        rw [ih (selected ++ [factor]) (by
          simp only [List.length_append, List.length_singleton]
          omega)]
        ring
      · rw [dif_neg hselect]
        have hnotTerminal : ¬ 2 * r ≤ selected.length + 1 := by
          omega
        rw [if_neg hnotTerminal]
        exact ih selected (by omega)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecTerminalElementaryBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecElementaryMass
    {α : Type*} (factorWeight : α → Real) : Nat → List α → Real
  | 0, _tail => 1
  | _k + 1, [] => 0
  | k + 1, factor :: tail =>
      iwaniecElementaryMass factorWeight (k + 1) tail +
        |factorWeight factor| * iwaniecElementaryMass factorWeight k tail

theorem iwaniecElementaryMass_nonneg
    {α : Type*} (factorWeight : α → Real) (k : Nat) (tail : List α) :
    0 ≤ iwaniecElementaryMass factorWeight k tail := by
  induction tail generalizing k with
  | nil =>
      cases k <;> simp [iwaniecElementaryMass]
  | cons factor tail ih =>
      cases k with
      | zero => simp [iwaniecElementaryMass]
      | succ k =>
          rw [iwaniecElementaryMass]
          exact add_nonneg (ih (k + 1))
            (mul_nonneg (abs_nonneg _) (ih k))

theorem iwaniecElementaryMass_le_cons
    {α : Type*} (factorWeight : α → Real) (k : Nat)
    (factor : α) (tail : List α) :
    iwaniecElementaryMass factorWeight k tail ≤
      iwaniecElementaryMass factorWeight k (factor :: tail) := by
  cases k with
  | zero => simp [iwaniecElementaryMass]
  | succ k =>
      rw [iwaniecElementaryMass]
      exact le_add_of_nonneg_right
        (mul_nonneg (abs_nonneg _)
          (iwaniecElementaryMass_nonneg factorWeight k tail))

theorem abs_iwaniecListEulerProduct_le_one
    {α : Type*} (factorWeight : α → Real) (tail : List α)
    (hfactor : ∀ factor ∈ tail, |1 - factorWeight factor| ≤ 1) :
    |iwaniecListEulerProduct factorWeight tail| ≤ 1 := by
  induction tail with
  | nil => simp [iwaniecListEulerProduct]
  | cons factor tail ih =>
      rw [iwaniecListEulerProduct_cons, abs_mul]
      have hhead := hfactor factor (by simp)
      have htail : ∀ next ∈ tail, |1 - factorWeight next| ≤ 1 := by
        intro next hnext
        exact hfactor next (by simp [hnext])
      exact mul_le_one₀ hhead (abs_nonneg _) (ih htail)

/-- Terminal stopped mass is bounded by the elementary symmetric mass of the
remaining number of selections. -/
theorem iwaniecCubicTerminalMass_le_elementary
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α)
    (hdepth : selected.length < 2 * r)
    (hfactor : ∀ factor ∈ tail, |1 - factorWeight factor| ≤ 1) :
    iwaniecCubicTerminalMass r evenRestriction factorWeight selected tail ≤
      iwaniecElementaryMass factorWeight
        (2 * r - selected.length) tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecCubicTerminalMass,
        iwaniecElementaryMass_nonneg]
  | cons factor tail ih =>
      have htailFactor :
          ∀ next ∈ tail, |1 - factorWeight next| ≤ 1 := by
        intro next hnext
        exact hfactor next (by simp [hnext])
      have hremainPos : 0 < 2 * r - selected.length :=
        Nat.sub_pos_of_lt hdepth
      obtain ⟨remaining, hremain⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt hremainPos)
      rw [iwaniecCubicTerminalMass]
      rw [hremain]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [dif_pos hselect]
        rw [iwaniecElementaryMass]
        have hskip := ih selected hdepth htailFactor
        rw [hremain] at hskip
        have hchildDepth : (selected ++ [factor]).length < 2 * r := by
          simpa using hselect.1
        have hchild := ih (selected ++ [factor]) hchildDepth htailFactor
        have hchildIndex :
            2 * r - (selected ++ [factor]).length = remaining := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [hchildIndex] at hchild
        exact add_le_add hskip
          (mul_le_mul_of_nonneg_left hchild (abs_nonneg _))
      · rw [dif_neg hselect]
        by_cases hterminal : 2 * r ≤ selected.length + 1
        · rw [if_pos hterminal]
          have hremaining : remaining = 0 := by omega
          subst remaining
          rw [iwaniecElementaryMass]
          have hskip := ih selected hdepth htailFactor
          rw [hremain] at hskip
          have heuler := abs_iwaniecListEulerProduct_le_one
            factorWeight tail htailFactor
          simpa [iwaniecElementaryMass] using
            add_le_add hskip
              (mul_le_mul_of_nonneg_left heuler (abs_nonneg _))
        · rw [if_neg hterminal]
          rw [iwaniecElementaryMass]
          have hskip := ih selected hdepth htailFactor
          rw [hremain] at hskip
          exact hskip.trans
            (iwaniecElementaryMass_le_cons factorWeight (remaining + 1)
              factor tail)

/-- Sharp elementary-symmetric inequality for the list carrier. -/
theorem factorial_mul_iwaniecElementaryMass_le_sum_pow
    {α : Type*} (factorWeight : α → Real) (k : Nat) (tail : List α) :
    (k.factorial : Real) * iwaniecElementaryMass factorWeight k tail ≤
      (tail.map fun factor => |factorWeight factor|).sum ^ k := by
  induction tail generalizing k with
  | nil =>
      cases k with
      | zero => simp [iwaniecElementaryMass]
      | succ k => simp [iwaniecElementaryMass]
  | cons factor tail ih =>
      cases k with
      | zero => simp [iwaniecElementaryMass]
      | succ k =>
          let total := (tail.map fun next => |factorWeight next|).sum
          let atom := |factorWeight factor|
          have htotal : 0 ≤ total := by
            dsimp [total]
            apply List.sum_nonneg
            intro value hvalue
            obtain ⟨next, _hnext, rfl⟩ := List.mem_map.mp hvalue
            exact abs_nonneg _
          have hatom : 0 ≤ atom := abs_nonneg _
          have hsame := ih (k + 1)
          have hprevious := ih k
          have hscaled :
              (((k + 1 : Nat) : Real) * atom) *
                  ((k.factorial : Real) *
                    iwaniecElementaryMass factorWeight k tail) ≤
                (((k + 1 : Nat) : Real) * atom) * total ^ k :=
            mul_le_mul_of_nonneg_left hprevious
              (mul_nonneg (by positivity) hatom)
          have hbernoulli :
              total ^ (k + 1) +
                  (((k + 1 : Nat) : Real) * total ^ k) * atom ≤
                (total + atom) ^ (k + 1) := by
            simpa [Nat.add_sub_cancel, mul_assoc, mul_comm, mul_left_comm] using
              (pow_add_mul_le_add_pow htotal
                (by positivity : 0 ≤ 2 * total + atom) (k + 1))
          rw [iwaniecElementaryMass, Nat.factorial_succ, Nat.cast_mul]
          change
            (((k + 1 : Nat) : Real) * (k.factorial : Real)) *
                (iwaniecElementaryMass factorWeight (k + 1) tail +
                  atom * iwaniecElementaryMass factorWeight k tail) ≤
              (atom :: tail.map fun next => |factorWeight next|).sum ^ (k + 1)
          change _ ≤ (atom + total) ^ (k + 1)
          calc
            (((k + 1 : Nat) : Real) * (k.factorial : Real)) *
                (iwaniecElementaryMass factorWeight (k + 1) tail +
                  atom * iwaniecElementaryMass factorWeight k tail) =
              (k + 1).factorial *
                  iwaniecElementaryMass factorWeight (k + 1) tail +
                (((k + 1 : Nat) : Real) * atom) *
                  ((k.factorial : Real) *
                    iwaniecElementaryMass factorWeight k tail) := by
                rw [Nat.factorial_succ, Nat.cast_mul]
                ring
            _ ≤ total ^ (k + 1) +
                (((k + 1 : Nat) : Real) * atom) * total ^ k :=
              add_le_add hsame hscaled
            _ = total ^ (k + 1) +
                (((k + 1 : Nat) : Real) * total ^ k) * atom := by ring
            _ ≤ (total + atom) ^ (k + 1) := hbernoulli
            _ = (atom + total) ^ (k + 1) := by rw [add_comm]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAElementaryLayers -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecElementaryMass_eq_sublistsLen_sum
    {α : Type*} (weight : α → Real) (factors : List α) (k : Nat) :
    iwaniecElementaryMass weight k factors =
      ((factors.sublistsLen k).map fun extension =>
        (extension.map fun p => |weight p|).prod).sum := by
  induction factors generalizing k with
  | nil => cases k <;> simp [iwaniecElementaryMass]
  | cons p factors ih =>
      cases k with
      | zero => simp [iwaniecElementaryMass]
      | succ k =>
          rw [iwaniecElementaryMass, List.sublistsLen_succ_cons,
            List.map_append, List.sum_append, ih (k + 1), ih k]
          simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
          rw [List.sum_map_mul_left_real]

theorem iwaniecFilteredCount_le_weightedSum
    {α : Type*} (values : List α) (pred : α → Bool) (weight : α → Real)
    (hnonneg : ∀ a ∈ values, 0 ≤ weight a)
    (hselected : ∀ a ∈ values, pred a = true → 1 ≤ weight a) :
    ((values.filter pred).length : Real) ≤ (values.map weight).sum := by
  induction values with
  | nil => simp
  | cons a values ih =>
      have htail := ih (fun b hb => hnonneg b (by simp [hb]))
        (fun b hb => hselected b (by simp [hb]))
      cases hpa : pred a with
      | true =>
          have ha := hselected a (by simp) hpa
          simp [List.filter_cons, hpa]
          linarith
      | false =>
          have ha := hnonneg a (by simp)
          simp [List.filter_cons, hpa]
          linarith

theorem iwaniecReciprocalListProduct (factors : List Nat) :
    (factors.map (fun p : Nat => (p : Real)⁻¹)).prod = (factors.prod : Real)⁻¹ := by
  induction factors with
  | nil => simp
  | cons p factors ih => simp [ih, Nat.cast_mul, mul_comm]

theorem iwaniecCubicRealProductCount_le_choose
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat) :
    iwaniecCubicRealProductCount offset level factors k ≤ factors.length.choose k := by
  classical
  unfold iwaniecCubicRealProductCount
  simpa only [List.length_sublistsLen] using
    List.length_filter_le
      (fun extension => decide (iwaniecCubicRealAdmissible offset level extension ∧
        (extension.prod : Real) < level)) (factors.sublistsLen k)

/-- Long-tuple estimate from the paper's strict product bound, retaining the
full reciprocal product rather than counting arbitrary prime choices. -/
theorem iwaniecCubicRealProductCount_le_level_elementary
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat)
    (hlevel : 0 ≤ level) (hpositive : ∀ p ∈ factors, 0 < p) :
    (iwaniecCubicRealProductCount offset level factors k : Real) ≤
      level * iwaniecElementaryMass (fun p : Nat => (p : Real)⁻¹) k factors := by
  classical
  let values := factors.sublistsLen k
  let pred := fun extension : List Nat =>
    decide (iwaniecCubicRealAdmissible offset level extension ∧
      (extension.prod : Real) < level)
  let weight := fun extension : List Nat => level * (extension.prod : Real)⁻¹
  have hbound : ((values.filter pred).length : Real) ≤ (values.map weight).sum := by
    apply iwaniecFilteredCount_le_weightedSum
    · intro extension hext
      dsimp [weight]
      positivity
    · intro extension hext hpred
      have hlt : (extension.prod : Real) < level := (of_decide_eq_true hpred).2
      have hsub := (List.mem_sublistsLen.mp hext).1
      have hprod : 0 < extension.prod := List.prod_pos (fun p hp =>
        hpositive p (hsub.subset hp))
      have hprodReal : (0 : Real) < extension.prod := by exact_mod_cast hprod
      dsimp [weight]
      rw [← div_eq_mul_inv, le_div_iff₀ hprodReal, one_mul]
      exact hlt.le
  change (iwaniecCubicRealProductCount offset level factors k : Real) ≤ _ at hbound
  rw [iwaniecElementaryMass_eq_sublistsLen_sum]
  simp only [abs_inv, Nat.abs_cast, iwaniecReciprocalListProduct]
  dsimp [weight, values] at hbound
  rwa [List.sum_map_mul_left_real] at hbound

theorem factorial_mul_iwaniecCubicRealProductCount_le
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat)
    (hlevel : 0 ≤ level) (hpositive : ∀ p ∈ factors, 0 < p) :
    (k.factorial : Real) * iwaniecCubicRealProductCount offset level factors k ≤
      level * (factors.map (fun p : Nat => (p : Real)⁻¹)).sum ^ k := by
  have hcount := iwaniecCubicRealProductCount_le_level_elementary
    offset level factors k hlevel hpositive
  have hscaled := mul_le_mul_of_nonneg_left hcount
    (by positivity : (0 : Real) ≤ k.factorial)
  have helementary := factorial_mul_iwaniecElementaryMass_le_sum_pow
    (fun p : Nat => (p : Real)⁻¹) k factors
  simp only [abs_inv, Nat.abs_cast] at helementary
  have hweighted := mul_le_mul_of_nonneg_left helementary hlevel
  nlinarith

/-- The actual paper count, including all constraints, has the reciprocal
factorial bound used in its long-layer tail. -/
theorem iwaniecCubicRealProductCount_le_reciprocal_factorial
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat)
    (hlevel : 0 ≤ level) (hpositive : ∀ p ∈ factors, 0 < p) :
    (iwaniecCubicRealProductCount offset level factors k : Real) ≤
      level * (factors.map (fun p : Nat => (p : Real)⁻¹)).sum ^ k / k.factorial := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0 : Real) < k.factorial)]
  simpa only [mul_comm] using factorial_mul_iwaniecCubicRealProductCount_le
    offset level factors k hlevel hpositive

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAFactorialTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecFactorialTerm (M : Real) (k : Nat) : Real := M ^ k / k.factorial

theorem iwaniecFactorialTerm_nonneg {M : Real} (hM : 0 ≤ M) (k : Nat) :
    0 ≤ iwaniecFactorialTerm M k := by
  unfold iwaniecFactorialTerm
  positivity

theorem iwaniecFactorialTerm_succ (M : Real) (k : Nat) :
    iwaniecFactorialTerm M (k + 1) =
      (M / (k + 1 : Nat)) * iwaniecFactorialTerm M k := by
  unfold iwaniecFactorialTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp

theorem iwaniecFactorialTerm_succ_le_half
    {M : Real} (hM : 0 ≤ M) (k : Nat) (hthreshold : 2 * M ≤ (k + 1 : Nat)) :
    iwaniecFactorialTerm M (k + 1) ≤ (1 / 2 : Real) * iwaniecFactorialTerm M k := by
  rw [iwaniecFactorialTerm_succ]
  apply mul_le_mul_of_nonneg_right _ (iwaniecFactorialTerm_nonneg hM k)
  rw [div_le_iff₀ (by positivity : (0 : Real) < (k + 1 : Nat))]
  linarith

theorem iwaniecFactorialTerm_shift_le_geometric
    {M : Real} (hM : 0 ≤ M) (K j : Nat)
    (hthreshold : 2 * M ≤ (K + 1 : Nat)) :
    iwaniecFactorialTerm M (K + j) ≤
      iwaniecFactorialTerm M K * (1 / 2 : Real) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hKj : ((K + 1 : Nat) : Real) ≤ (K + j + 1 : Nat) := by
        exact_mod_cast (show K + 1 ≤ K + j + 1 by omega)
      have hstep := iwaniecFactorialTerm_succ_le_half hM (K + j)
        (hthreshold.trans hKj)
      have hscaled := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : Real) ≤ 1 / 2)
      simp only [Nat.add_succ, pow_succ]
      nlinarith

/-- The entire finite factorial tail is at most twice its first term once
`K+1 ≥ 2M`; no hidden tail summability premise is required. -/
theorem iwaniecFactorialTerm_sum_tail_le
    {M : Real} (hM : 0 ≤ M) (K upper : Nat)
    (hthreshold : 2 * M ≤ (K + 1 : Nat)) :
    (∑ k ∈ Finset.Ico K upper, iwaniecFactorialTerm M k) ≤
      2 * iwaniecFactorialTerm M K := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hgeom : (∑ j ∈ Finset.range (upper - K), (1 / 2 : Real) ^ j) ≤ 2 := by
    have h := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : Real))
      (m := 0) (n := upper - K) (by norm_num) (by norm_num)
    norm_num at h
    simpa using h
  calc
    (∑ j ∈ Finset.range (upper - K), iwaniecFactorialTerm M (K + j)) ≤
        ∑ j ∈ Finset.range (upper - K),
          iwaniecFactorialTerm M K * (1 / 2 : Real) ^ j :=
      Finset.sum_le_sum (fun j _hj =>
        iwaniecFactorialTerm_shift_le_geometric hM K j hthreshold)
    _ = iwaniecFactorialTerm M K *
        ∑ j ∈ Finset.range (upper - K), (1 / 2 : Real) ^ j := by rw [Finset.mul_sum]
    _ ≤ iwaniecFactorialTerm M K * 2 :=
      mul_le_mul_of_nonneg_left hgeom (iwaniecFactorialTerm_nonneg hM K)
    _ = 2 * iwaniecFactorialTerm M K := by ring

theorem iwaniecCubicRealProductCount_sum_tail_le
    (offset : Nat) (level : Real) (factors : List Nat) (K upper : Nat)
    (hlevel : 0 ≤ level) (hpositive : ∀ p ∈ factors, 0 < p)
    (hthreshold : 2 * (factors.map (fun p : Nat => (p : Real)⁻¹)).sum ≤ (K + 1 : Nat)) :
    (∑ k ∈ Finset.Ico K upper,
      (iwaniecCubicRealProductCount offset level factors k : Real)) ≤
        2 * level * (factors.map (fun p : Nat => (p : Real)⁻¹)).sum ^ K / K.factorial := by
  let M := (factors.map (fun p : Nat => (p : Real)⁻¹)).sum
  have hM : 0 ≤ M := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    positivity
  have htail := iwaniecFactorialTerm_sum_tail_le hM K upper hthreshold
  have hpoint : ∀ k : Nat,
      (iwaniecCubicRealProductCount offset level factors k : Real) ≤
        level * iwaniecFactorialTerm M k := by
    intro k
    have h := iwaniecCubicRealProductCount_le_reciprocal_factorial
      offset level factors k hlevel hpositive
    simpa only [M, iwaniecFactorialTerm, mul_div_assoc] using h
  calc
    (∑ k ∈ Finset.Ico K upper,
        (iwaniecCubicRealProductCount offset level factors k : Real)) ≤
        ∑ k ∈ Finset.Ico K upper, level * iwaniecFactorialTerm M k :=
      Finset.sum_le_sum (fun k _hk => hpoint k)
    _ = level * ∑ k ∈ Finset.Ico K upper, iwaniecFactorialTerm M k := by
      rw [Finset.mul_sum]
    _ ≤ level * (2 * iwaniecFactorialTerm M K) :=
      mul_le_mul_of_nonneg_left htail hlevel
    _ = _ := by unfold iwaniecFactorialTerm M; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBonferroniTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators NNReal

noncomputable def corridorElementaryMass (Q : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ subset ∈ Q.powersetCard k,
    (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ)

noncomputable def corridorPrimeReciprocalMass (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q, (q : ℝ)⁻¹

theorem corridorPowersetTailMass_antitone
    (Q : Finset ℕ) {K L : ℕ} (hKL : K ≤ L) :
    corridorPowersetTailMass Q L ≤ corridorPowersetTailMass Q K := by
  classical
  unfold corridorPowersetTailMass corridorPowersetTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro subset hsubset
    rw [Finset.mem_filter] at hsubset ⊢
    exact ⟨hsubset.1, hKL.trans hsubset.2⟩
  · intro subset hsubset hnot
    positivity

theorem corridorPowersetTailMass_eq_sum_elementary
    (Q : Finset ℕ) (K : ℕ) :
    corridorPowersetTailMass Q K =
      ∑ k ∈ Finset.Ico K (Q.card + 1), corridorElementaryMass Q k := by
  classical
  unfold corridorPowersetTailMass
  let tail := corridorPowersetTail Q K
  have hmaps : ∀ subset ∈ tail,
      subset.card ∈ Finset.Ico K (Q.card + 1) := by
    intro subset hsubset
    have hs := Finset.mem_filter.mp hsubset
    have hsubQ := Finset.mem_powerset.mp hs.1
    exact Finset.mem_Ico.mpr ⟨hs.2, Nat.lt_succ_of_le (Finset.card_le_card hsubQ)⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun subset : Finset ℕ =>
      (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ))
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro k hk
  unfold corridorElementaryMass
  apply Finset.sum_congr
  · ext subset
    simp only [tail, corridorPowersetTail, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hK⟩, hcard⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      have hkLower := (Finset.mem_Ico.mp hk).1
      exact ⟨⟨hsub, by omega⟩, hcard⟩
  · intro subset hsubset
    rfl

noncomputable def corridorReciprocalWeightNN (q : ℕ) : NNReal :=
  (q : NNReal)⁻¹

theorem corridorElementaryMass_le_factorialTerm
    (Q : Finset ℕ) (k : ℕ) :
    corridorElementaryMass Q k ≤
      corridorPrimeReciprocalMass Q ^ k / (k.factorial : ℝ) := by
  have hnn := finiteDistinctNNActivity_le_pow_div_factorial
    corridorReciprocalWeightNN Q k
  have hleft : (finiteDistinctNNActivity corridorReciprocalWeightNN Q k : ℝ) =
      corridorElementaryMass Q k := by
    unfold corridorElementaryMass finiteDistinctNNActivity corridorReciprocalWeightNN
    push_cast
    apply Finset.sum_congr rfl
    intro subset hsubset
    rw [Finset.prod_inv_distrib]
    rw [one_div]
  have hsum : ((∑ label ∈ Q, corridorReciprocalWeightNN label : NNReal) : ℝ) =
      corridorPrimeReciprocalMass Q := by
    unfold corridorPrimeReciprocalMass corridorReciprocalWeightNN
    simp only [NNReal.coe_sum, NNReal.coe_inv, NNReal.coe_natCast]
  have hnnR : (finiteDistinctNNActivity corridorReciprocalWeightNN Q k : ℝ) ≤
      (((∑ label ∈ Q, corridorReciprocalWeightNN label) ^ k /
        (k.factorial : NNReal) : NNReal) : ℝ) := by
    exact_mod_cast hnn
  rw [hleft, NNReal.coe_div, NNReal.coe_pow, hsum,
    NNReal.coe_natCast] at hnnR
  exact hnnR

theorem corridorPowersetTailMass_le_factorialTail
    (Q : Finset ℕ) (K : ℕ) :
    corridorPowersetTailMass Q K ≤
      ∑ k ∈ Finset.Ico K (Q.card + 1),
        iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) k := by
  rw [corridorPowersetTailMass_eq_sum_elementary]
  apply Finset.sum_le_sum
  intro k hk
  exact corridorElementaryMass_le_factorialTerm Q k

theorem corridorPowersetTailMass_le_twice_first
    (Q : Finset ℕ) (K : ℕ)
    (hthreshold : 2 * corridorPrimeReciprocalMass Q ≤ (K + 1 : ℕ)) :
    corridorPowersetTailMass Q K ≤
      2 * iwaniecFactorialTerm (corridorPrimeReciprocalMass Q) K := by
  have hmass : 0 ≤ corridorPrimeReciprocalMass Q := by
    unfold corridorPrimeReciprocalMass
    positivity
  exact (corridorPowersetTailMass_le_factorialTail Q K).trans
    (iwaniecFactorialTerm_sum_tail_le hmass K (Q.card + 1) hthreshold)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorMonomials -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

/-- Exactly the exponent pairs of all bivariate monomials of total degree at most d. -/
def corridorMonomialExponents (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion fun n => (Finset.univ : Finset (Fin 2)).finsuppAntidiag n

theorem mem_corridorMonomialExponents {d : ℕ} {e : Fin 2 →₀ ℕ} :
    e ∈ corridorMonomialExponents d ↔ e.sum (fun _ n => n) ≤ d := by
  simp only [corridorMonomialExponents, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
  constructor
  · rintro ⟨n, hn, he⟩
    omega
  · intro he
    exact ⟨e.sum (fun _ n => n), by omega, rfl⟩

/-- The exact r+1 column count in Lemma 5.1, using the library's stars-and-bars identity. -/
theorem corridorMonomialExponents_card (d : ℕ) :
    (corridorMonomialExponents d).card = (d + 2).choose 2 := by
  have hdisjoint : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint
      (fun n => (Finset.univ : Finset (Fin 2)).finsuppAntidiag n) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    exact hab ((Finset.mem_finsuppAntidiag.mp hea).1.symm.trans
      (Finset.mem_finsuppAntidiag.mp heb).1)
  calc
    (corridorMonomialExponents d).card =
        ∑ n ∈ Finset.range (d + 1), ((Finset.univ : Finset (Fin 2)).finsuppAntidiag n).card :=
      Finset.card_biUnion hdisjoint
    _ = ∑ n ∈ Finset.range (d + 1), (2 : ℕ).multichoose n := by
      apply Finset.sum_congr rfl
      intro n _
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_finsuppAntidiag_nat_eq_multichoose (s := (Finset.univ : Finset (Fin 2))) n
    _ = (d + 2).choose 2 := Nat.sum_range_multichoose d 2

def corridorInterpolationRowCount (d : ℕ) : ℕ := (d + 2).choose 2 - 1

theorem corridorInterpolationRowCount_succ (d : ℕ) :
    corridorInterpolationRowCount d + 1 = (d + 2).choose 2 := by
  have hpositive : 0 < (d + 2).choose 2 := Nat.choose_pos (by omega)
  unfold corridorInterpolationRowCount
  omega

/-- The real-coordinate entry bound R^d, with no integer rounding of R. -/
theorem corridor_eval_monomial_abs_le {d : ℕ} {R : ℝ}
    (x : Fin 2 → ℤ) (e : Fin 2 →₀ ℕ)
    (hR : 1 ≤ R) (hx : ∀ i, |(x i : ℝ)| ≤ R)
    (he : e.sum (fun _ n => n) ≤ d) :
    |(MvPolynomial.eval x (MvPolynomial.monomial e (1 : ℤ)) : ℝ)| ≤ R ^ d := by
  rw [MvPolynomial.eval_monomial, one_mul]
  simp only [Finsupp.prod, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  calc
    (∏ i ∈ e.support, |(x i : ℝ)| ^ e i) ≤ ∏ i ∈ e.support, R ^ e i := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact pow_nonneg (abs_nonneg _) _
      · intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = R ^ e.sum (fun _ n => n) := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ R ^ d := pow_le_pow_right₀ hR he

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorScales -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

/-! The exact parameters displayed in the paper. Every analytic use below
has an explicit large-positive-domain guard or is eventually at +infinity. -/

def ell (N : ℝ) : ℝ := Real.log N
def L (N : ℝ) : ℝ := Real.log (ell N)
def u (N : ℝ) : ℝ := 1000 * L N
def z (N : ℝ) : ℝ := N ^ (1 / u N)
def degree (N : ℝ) : ℕ := Nat.ceil (4 * u N)
def rows (N : ℝ) : ℕ := corridorInterpolationRowCount (degree N)
def band (N : ℝ) : ℕ := Nat.ceil (10000 * ell N ^ 2)
def supportGap (N : ℝ) : ℕ := Nat.ceil (ell N ^ 11)
def radius (N : ℝ) : ℕ := 2 * supportGap N + band N
def height (N : ℝ) : ℕ := Nat.ceil (Real.exp (L N ^ 6))
def rho (N : ℝ) : ℝ := Real.exp (-ell N / (20000 * L N))
def coefficientBound (N : ℝ) : ℝ :=
  ((rows N).factorial : ℝ) * (radius N : ℝ) ^ (degree N * rows N)
def valueBound (N : ℝ) : ℝ :=
  ((rows N : ℝ) + 1) * coefficientBound N * (4 * N) ^ degree N

theorem ell_tendsto : Tendsto ell atTop atTop := Real.tendsto_log_atTop
theorem L_tendsto : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ell_tendsto

theorem eventually_large_domain : ∀ᶠ N : ℝ in atTop, 1 < N ∧ 1 ≤ ell N ∧ 1 ≤ L N := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), ell_tendsto.eventually_ge_atTop 1,
    L_tendsto.eventually_ge_atTop 1] with N hN hell hL
  exact ⟨hN, hell, hL⟩

theorem exp_ell {N : ℝ} (hN : 0 < N) : Real.exp (ell N) = N := Real.exp_log hN
theorem exp_L {N : ℝ} (hell : 0 < ell N) : Real.exp (L N) = ell N := Real.exp_log hell

theorem z_pos {N : ℝ} (hN : 0 < N) (_hu : 0 < u N) : 0 < z N := Real.rpow_pos_of_pos hN _

theorem log_z {N : ℝ} (hN : 0 < N) (_hu : 0 < u N) : Real.log (z N) = ell N / u N := by
  rw [z, Real.log_rpow hN]
  simp only [ell, div_eq_mul_inv, one_mul, mul_comm]

theorem degree_lower (N : ℝ) : 4 * u N ≤ (degree N : ℝ) := Nat.le_ceil _

theorem degree_upper {N : ℝ} (hu : 0 ≤ u N) : (degree N : ℝ) ≤ 4 * u N + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu)).le

theorem degree_bounds {N : ℝ} (hL : 1 ≤ L N) :
    1 ≤ degree N ∧ (degree N : ℝ) ≤ 5000 * L N := by
  have hu : 0 < u N := by unfold u; linarith
  have hpos : 1 ≤ degree N := Nat.one_le_ceil_iff.mpr (mul_pos (by norm_num) hu)
  have hupper := degree_upper hu.le
  unfold u at hupper
  exact ⟨hpos, by linarith⟩

theorem rows_identity (N : ℝ) :
    2 * (rows N : ℝ) = (degree N : ℝ) ^ 2 + 3 * (degree N : ℝ) := by
  have hc := congrArg (fun n : ℕ => (n : ℝ)) (corridorInterpolationRowCount_succ (degree N))
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_choose_two, Nat.cast_ofNat] at hc
  unfold rows
  nlinarith

theorem rows_bounds {N : ℝ} (hL : 1 ≤ L N) :
    1 ≤ rows N ∧ (rows N : ℝ) ≤ 20000000 * L N ^ 2 := by
  obtain ⟨hd, hdUpper⟩ := degree_bounds hL
  have hdReal : (1 : ℝ) ≤ degree N := by exact_mod_cast hd
  have hidentity := rows_identity N
  have hdsq := pow_le_pow_left₀ (Nat.cast_nonneg (degree N)) hdUpper 2
  have hLsq : L N ≤ L N ^ 2 := by nlinarith
  have hrReal : (1 : ℝ) ≤ rows N := by nlinarith [sq_nonneg ((degree N : ℝ) - 1)]
  refine ⟨by exact_mod_cast hrReal, ?_⟩
  nlinarith

/-- The exact integer rounding leaves a full degree-sized margin in the divisor exponent. -/
theorem rows_div_u_ge_twice_degree {N : ℝ} (hu : 0 < u N) :
    2 * (degree N : ℝ) ≤ (rows N : ℝ) / u N := by
  apply (le_div_iff₀ hu).mpr
  have hid := rows_identity N
  have hlow := degree_lower N
  have hd0 : (0 : ℝ) ≤ degree N := Nat.cast_nonneg _
  have hprod := mul_nonneg hd0 (sub_nonneg.mpr hlow)
  nlinarith

/-- Any fixed power of log log N is negligible compared with log N. -/
theorem eventually_C_mul_L_pow_lt_ell (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, C * L N ^ k < ell N := by
  have ht := (Real.tendsto_exp_div_pow_atTop k).comp L_tendsto
  filter_upwards [ht.eventually_gt_atTop C, eventually_large_domain] with N h hdom
  change C < Real.exp (L N) / L N ^ k at h
  rw [exp_L (zero_lt_one.trans_le hdom.2.1)] at h
  exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hdom.2.2) k)).mp h

/-- Any fixed power of `log N` is negligible compared with `N`. -/
theorem eventually_C_mul_ell_pow_lt_N (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, C * ell N ^ k < N := by
  have ht := (Real.tendsto_exp_div_pow_atTop k).comp ell_tendsto
  filter_upwards [ht.eventually_gt_atTop C, eventually_large_domain] with N h hdom
  change C < Real.exp (ell N) / ell N ^ k at h
  rw [exp_ell (zero_lt_one.trans hdom.1)] at h
  exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hdom.2.1) k)).mp h

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.IwaniecPaperAShortLongBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecStrictPrimeReciprocalSum (z : Real) : Real :=
  ∑ p ∈ iwaniecStrictPrimePool z, (p : Real)⁻¹

theorem iwaniecStrictPrimePool_card_le {z : Real} (hz : 0 ≤ z) :
    ((iwaniecStrictPrimePool z).card : Real) ≤ z := by
  have hsub : iwaniecStrictPrimePool z ⊆ Finset.Icc 1 ⌊z⌋₊ := by
    intro p hp
    obtain ⟨hprime, hlt⟩ := mem_iwaniecStrictPrimePool.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_floor hlt.le⟩
  have hcard : (iwaniecStrictPrimePool z).card ≤ ⌊z⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (show ((iwaniecStrictPrimePool z).card : Real) ≤ (⌊z⌋₊ : Real) by
    exact_mod_cast hcard).trans (Nat.floor_le hz)

theorem iwaniecStrictPrimeReciprocalSum_eq_list (z : Real) :
    ((iwaniecDescendingFactors (iwaniecStrictPrimePool z)).map
        (fun p : Nat => (p : Real)⁻¹)).sum =
      iwaniecStrictPrimeReciprocalSum z := by
  let pool := iwaniecStrictPrimePool z
  let weight := fun p : Nat => (p : Real)⁻¹
  have hperm := Finset.sort_perm_toList pool (fun p q : Nat => q ≤ p)
  calc
    _ = (pool.toList.map weight).sum := (hperm.map weight).sum_eq
    _ = ∑ p ∈ pool, weight p := Finset.sum_map_toList pool weight

theorem iwaniecCubicRealProductCount_sum_short_le
    (offset : Nat) (level : Real) (factors : List Nat) (upper K : Nat)
    {z : Real} (hz : 1 ≤ z) (hsize : (factors.length : Real) ≤ z)
    (hupper : upper ≤ K) :
    (∑ k ∈ Finset.range upper,
      (iwaniecCubicRealProductCount offset level factors k : Real)) ≤ 3 * z ^ K := by
  have hterm : ∀ k ∈ Finset.range upper,
      (iwaniecCubicRealProductCount offset level factors k : Real) ≤
        z ^ K * (1 / (k.factorial : Real)) := by
    intro k hk
    have hcount : (iwaniecCubicRealProductCount offset level factors k : Real) ≤
        factors.length.choose k := by
      exact_mod_cast iwaniecCubicRealProductCount_le_choose offset level factors k
    have hchoose := Nat.choose_le_pow_div (α := Real) k factors.length
    have hpower : (factors.length : Real) ^ k ≤ z ^ K := by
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
        ∑ k ∈ Finset.range upper, z ^ K * (1 / (k.factorial : Real)) :=
      Finset.sum_le_sum hterm
    _ = z ^ K * ∑ k ∈ Finset.range upper, (1 : Real) / k.factorial := by
      rw [Finset.mul_sum]
    _ ≤ z ^ K * Real.exp 1 := mul_le_mul_of_nonneg_left hexp (pow_nonneg (by linarith) _)
    _ ≤ z ^ K * 3 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (pow_nonneg (by linarith) _)
    _ = 3 * z ^ K := by ring

/-- Quantitative short/long support estimate at the paper's literal prime
cutoff.  Both terms retain their genuine counting/reciprocal origin. -/
theorem iwaniecPaperSupportCount_short_long_bound
    (rank K : Nat) {level z : Real} (hlevel : 0 ≤ level) (hz : 1 ≤ z)
    (hthreshold : 2 * iwaniecStrictPrimeReciprocalSum z ≤ (K + 1 : Nat)) :
    (iwaniecPaperSupportCount rank level z : Real) ≤
      3 * z ^ K + 2 * level * (iwaniecStrictPrimeReciprocalSum z) ^ K / K.factorial := by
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
  · have hshort := iwaniecCubicRealProductCount_sum_short_le
      offset level factors K K hz hsize le_rfl
    have hlong := iwaniecCubicRealProductCount_sum_tail_le
      offset level factors K (rank + 1) hlevel hpos (by rwa [hrecip])
    rw [hrecip] at hlong
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun k => (iwaniecCubicRealProductCount offset level factors k : Real)) hK
    rw [← hsplit]
    exact add_le_add hshort hlong
  · have hshort := iwaniecCubicRealProductCount_sum_short_le
      offset level factors (rank + 1) K hz hsize (by omega)
    have htailNonneg : 0 ≤
        2 * level * (iwaniecStrictPrimeReciprocalSum z) ^ K / K.factorial := by positivity
    exact hshort.trans (le_add_of_nonneg_right htailNonneg)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStrictPrimeSuffix -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecDescendingFactors_strict
    (pool : Finset Nat) :
    (iwaniecDescendingFactors pool).Pairwise (fun p q => q < p) := by
  have horder : (iwaniecDescendingFactors pool).Pairwise (fun p q => q ≤ p) :=
    Finset.pairwise_sort _ _
  have hnodup : (iwaniecDescendingFactors pool).Nodup := Finset.sort_nodup _ _
  exact (horder.and hnodup).imp (by intro p q h; omega)

theorem iwaniecStrictList_drop_eq_filter
    (factors : List Nat) (horder : factors.Pairwise (fun p q => q < p))
    (i : Fin factors.length) :
    factors.drop (i.val + 1) = factors.filter (fun q => q < factors[i]) := by
  induction factors with
  | nil => exact Fin.elim0 i
  | cons p tail ih =>
      have hpair := List.pairwise_cons.mp horder
      refine Fin.cases ?_ (fun j => ?_) i
      · have hfilter : tail.filter (fun q => q < p) = tail := by
          apply List.filter_eq_self.mpr
          intro q hq
          simpa using hpair.1 q hq
        change tail = (p :: tail).filter (fun q => decide (q < p))
        simpa only [List.filter_cons, lt_self_iff_false, decide_false,
          Bool.false_eq_true, if_false] using hfilter.symm
      · have hnot : ¬p < tail[j] := by
          have hlt := hpair.1 tail[j] (List.getElem_mem j.isLt)
          omega
        change tail.drop (j.val + 1) =
          (p :: tail).filter (fun q => decide (q < tail[j]))
        simpa only [List.filter_cons, hnot, decide_false,
          Bool.false_eq_true, if_false] using ih hpair.2 j

/-- After selecting a prime from a complete strict prime pool, the remaining
suffix is exactly the complete prime pool below that prime. -/
theorem iwaniecStrictPrimeSuffix
    (z : Real)
    (i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length) :
    let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
    factors.drop (i.val + 1) =
      iwaniecDescendingFactors (iwaniecStrictPrimePool (factors[i] : Real)) := by
  dsimp
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  have hselected : factors[i] ∈ iwaniecStrictPrimePool z := by
    have hmem : factors[i] ∈ factors := List.getElem_mem i.isLt
    exact (Finset.mem_sort _).1 hmem
  have hselectedLt : (factors[i] : Real) < z :=
    (mem_iwaniecStrictPrimePool.mp hselected).2
  have hdrop := List.drop_sublist (i.val + 1) factors
  have hsorted := iwaniecDescendingFactors_toFinset_of_orderedSublist hdrop
  have hfilter := iwaniecStrictList_drop_eq_filter factors
    (iwaniecDescendingFactors_strict _) i
  have hset : (factors.drop (i.val + 1)).toFinset =
      iwaniecStrictPrimePool (factors[i] : Real) := by
    ext q
    rw [List.mem_toFinset, hfilter, List.mem_filter, mem_iwaniecStrictPrimePool]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hqMem, hqLt⟩
      have hqPool : q ∈ iwaniecStrictPrimePool z := by
        simpa [factors, iwaniecDescendingFactors] using hqMem
      exact ⟨(mem_iwaniecStrictPrimePool.mp hqPool).1, by exact_mod_cast hqLt⟩
    · rintro ⟨hqPrime, hqLt⟩
      have hqPool : q ∈ iwaniecStrictPrimePool z :=
        mem_iwaniecStrictPrimePool.mpr ⟨hqPrime, hqLt.trans hselectedLt⟩
      exact ⟨by simpa [factors, iwaniecDescendingFactors] using hqPool,
        by exact_mod_cast hqLt⟩
  change factors.drop (i.val + 1) = _
  rw [← hsorted, hset]
  rfl

theorem iwaniecSum_descendingFactors
    (pool : Finset Nat) (weight : Nat → Nat) :
    (∑ i : Fin (iwaniecDescendingFactors pool).length,
      weight (iwaniecDescendingFactors pool)[i]) =
        ∑ p ∈ pool, weight p := by
  classical
  apply Finset.sum_bij (fun i _hi => (iwaniecDescendingFactors pool)[i])
  · intro i hi
    have hmem : (iwaniecDescendingFactors pool)[i] ∈ iwaniecDescendingFactors pool :=
      List.getElem_mem i.isLt
    exact (Finset.mem_sort _).1 hmem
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

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperSupportRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecCubicRealTotalCount_strictPrimeRecursion
    (offset : Nat) (level z : Real) (depth : Nat) :
    iwaniecCubicRealTotalCount offset level
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (depth + 1) =
      1 + ∑ p ∈ iwaniecStrictPrimePool z,
        if Even offset ∨ (p : Real) ^ 3 < level then
          iwaniecCubicRealTotalCount (offset + 1) (level / p)
            (iwaniecDescendingFactors (iwaniecStrictPrimePool p)) depth
        else 0 := by
  classical
  rw [iwaniecCubicRealTotalCount_succ]
  apply congrArg (fun n : Nat => 1 + n)
  calc
    _ = ∑ i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length,
        if Even offset ∨
            ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) ^ 3 < level then
          iwaniecCubicRealTotalCount (offset + 1)
            (level / (iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i])
            (iwaniecDescendingFactors (iwaniecStrictPrimePool
              ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real))) depth
        else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [iwaniecStrictPrimeSuffix z i]
    _ = _ := iwaniecSum_descendingFactors (iwaniecStrictPrimePool z)
      (fun p => if Even offset ∨ (p : Real) ^ 3 < level then
        iwaniecCubicRealTotalCount (offset + 1) (level / p)
          (iwaniecDescendingFactors (iwaniecStrictPrimePool p)) depth else 0)

theorem iwaniecPaperSupportCount_even_eq_realTotalCount
    (r : Nat) {level : Real} (hlevel : 1 < level) (z : Real) :
    iwaniecPaperSupportCount (2 * r) level z =
      iwaniecCubicRealTotalCount 1 level
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (2 * r) := by
  unfold iwaniecPaperSupportCount iwaniecCubicRealTotalCount
  have heven : Even (2 * r) := ⟨r, by omega⟩
  rw [if_pos heven]
  apply Finset.sum_congr rfl
  intro k hk
  apply iwaniecCubicRealProductCount_eq_cubicFirst _ _ k hlevel
  · apply iwaniecDescendingFactors_positive
    intro p hp
    exact (mem_iwaniecStrictPrimePool.mp hp).1
  · exact Finset.pairwise_sort _ _

/-- First identity in Lemma 17, at the strict cutoff `z`. -/
theorem iwaniecPaperSupportCount_odd_recursion
    (r : Nat) {level z : Real} (hlevel : 1 < level) (hz : z ≤ level) :
    iwaniecPaperSupportCount (2 * r + 1) level z =
      1 + ∑ p ∈ iwaniecStrictPrimePool z,
        iwaniecPaperSupportCount (2 * r) (level / p) p := by
  classical
  rw [iwaniecPaperSupportCount_eq_realTotalCount _ hlevel hz]
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  rw [if_neg (Nat.not_even_iff_odd.mpr hodd),
    iwaniecCubicRealTotalCount_strictPrimeRecursion]
  have hEvenZero : Even (0 : Nat) := ⟨0, rfl⟩
  simp only [hEvenZero, true_or, if_true, zero_add]
  apply congrArg (fun n : Nat => 1 + n)
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpPrime, hpLt⟩ := mem_iwaniecStrictPrimePool.mp hp
  have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hchild : 1 < level / p := by
    rw [lt_div_iff₀ hpPos, one_mul]
    exact hpLt.trans_le hz
  exact (iwaniecPaperSupportCount_even_eq_realTotalCount r hchild p).symm

/-- Definition-derived second recursion.  The empty tuple contributes `1`;
the printed Lemma 17 display omits it. -/
theorem iwaniecPaperSupportCount_even_recursion_with_unit
    (r : Nat) {level z : Real} (hlevel : 1 < level)
    (hcutoff : ∀ p ∈ iwaniecStrictPrimePool z, (p : Real) ^ 3 < level) :
    iwaniecPaperSupportCount (2 * r + 2) level z =
      1 + ∑ p ∈ iwaniecStrictPrimePool z,
        iwaniecPaperSupportCount (2 * r + 1) (level / p) p := by
  classical
  have hrank : 2 * r + 2 = 2 * (r + 1) := by omega
  rw [hrank, iwaniecPaperSupportCount_even_eq_realTotalCount (r + 1) hlevel z,
    ← hrank]
  change iwaniecCubicRealTotalCount 1 level
    (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) ((2 * r + 1) + 1) = _
  rw [iwaniecCubicRealTotalCount_strictPrimeRecursion]
  have hoff : 1 + 1 = 0 + 2 := rfl
  simp only [hoff, iwaniecCubicRealTotalCount_add_two]
  apply congrArg (fun n : Nat => 1 + n)
  apply Finset.sum_congr rfl
  intro p hp
  have hcubic := hcutoff p hp
  rw [if_pos (Or.inr hcubic)]
  have hprime := (mem_iwaniecStrictPrimePool.mp hp).1
  have hpPos : (0 : Real) < p := by exact_mod_cast hprime.pos
  have hpOne : (1 : Real) ≤ p := by exact_mod_cast hprime.pos
  have hpSquare : (p : Real) ^ 2 ≤ (p : Real) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpOne) (sq_nonneg (p : Real))]
  have hpLower : (p : Real) ≤ (p : Real) ^ 2 := by nlinarith
  have hchild : 1 < level / p := by
    rw [lt_div_iff₀ hpPos, one_mul]
    exact hpLower.trans_lt (hpSquare.trans_lt hcubic)
  have hchildCutoff : (p : Real) ≤ level / p := by
    rw [le_div_iff₀ hpPos]
    nlinarith [hpSquare.trans_lt hcubic]
  rw [iwaniecPaperSupportCount_eq_realTotalCount _ hchild hchildCutoff]
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveFunctions -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


/-!
# Iwaniec 1971 Section 3 sieve functions

These are the literal functions in equations (3.1)--(3.3).  `gEven n` is
`g_(2n+2)` and `gOdd n` is `g_(2n+3)` in the paper.
-/

def iwaniecGTwo (s : Real) : Real :=
  if 2 ≤ s ∧ s ≤ 4 then 3 * Real.log (3 / (s - 1)) + s - 4 else 0

mutual
  noncomputable def iwaniecGEven : Nat → Real → Real
    | 0 => iwaniecGTwo
    | n + 1 => fun s =>
        if s ≤ (6 : Real) + 2 * n then
          ∫ t in s..((6 : Real) + 2 * n),
            iwaniecGOdd n (t - 1) / (t - 1)
        else 0

  noncomputable def iwaniecGOdd : Nat → Real → Real
    | n => fun s =>
        if s ≤ 3 then
          ∫ t in (3 : Real)..((5 : Real) + 2 * n),
            iwaniecGEven n (t - 1) / (t - 1)
        else if s ≤ (5 : Real) + 2 * n then
          ∫ t in s..((5 : Real) + 2 * n),
            iwaniecGEven n (t - 1) / (t - 1)
        else 0
end

@[simp]
theorem iwaniecGEven_zero (s : Real) :
    iwaniecGEven 0 s = iwaniecGTwo s := by
  rw [iwaniecGEven]

theorem iwaniecGEven_succ (n : Nat) {s : Real}
    (hupper : s ≤ (6 : Real) + 2 * n) :
    iwaniecGEven (n + 1) s =
      ∫ t in s..((6 : Real) + 2 * n),
        iwaniecGOdd n (t - 1) / (t - 1) := by
  simp [iwaniecGEven, hupper]

theorem iwaniecGEven_succ_eq_zero
    (n : Nat) {s : Real} (hupper : (6 : Real) + 2 * n ≤ s) :
    iwaniecGEven (n + 1) s = 0 := by
  rcases hupper.eq_or_lt with heq | hlt
  · subst s
    simp [iwaniecGEven]
  · simp [iwaniecGEven, not_le.mpr hlt]

theorem iwaniecGOdd_of_three_le
    (n : Nat) {s : Real} (hlower : 3 ≤ s)
    (hupper : s ≤ (5 : Real) + 2 * n) :
    iwaniecGOdd n s =
      ∫ t in s..((5 : Real) + 2 * n),
        iwaniecGEven n (t - 1) / (t - 1) := by
  rcases hlower.eq_or_lt with heq | hlt
  · subst s
    simp [iwaniecGOdd]
  · simp [iwaniecGOdd, not_le.mpr hlt, hupper]

theorem iwaniecGOdd_of_le_three
    (n : Nat) {s : Real} (hs : s ≤ 3) :
    iwaniecGOdd n s = iwaniecGOdd n 3 := by
  rcases hs.eq_or_lt with heq | hlt
  · subst s
    rfl
  · simp [iwaniecGOdd, hlt.le]

theorem iwaniecGOdd_eq_zero
    (n : Nat) {s : Real} (hupper : (5 : Real) + 2 * n ≤ s) :
    iwaniecGOdd n s = 0 := by
  rcases hupper.eq_or_lt with heq | hlt
  · subst s
    have hn : (0 : Real) ≤ n := by positivity
    have hthree : ¬(5 + 2 * (n : Real)) ≤ 3 := by linarith
    simp [iwaniecGOdd, hthree]
  · have hn : (0 : Real) ≤ n := by positivity
    have hthreeLt : (3 : Real) < 5 + 2 * (n : Real) := by linarith
    have hthree : ¬s ≤ 3 := not_le.mpr (hthreeLt.trans hlt)
    simp [iwaniecGOdd, hthree, not_le.mpr hlt]

theorem iwaniecGTwo_eq
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecGTwo s = 3 * Real.log (3 / (s - 1)) + s - 4 := by
  simp [iwaniecGTwo, hlower, hupper]

theorem iwaniecGTwo_eq_zero_of_four_le
    {s : Real} (hs : 4 ≤ s) :
    iwaniecGTwo s = 0 := by
  rcases hs.eq_or_lt with heq | hlt
  · subst s
    norm_num [iwaniecGTwo]
  · simp [iwaniecGTwo, not_le.mpr hlt]

theorem iwaniecGEven_eq_zero_of_boundary
    (n : Nat) {s : Real} (hboundary : (4 : Real) + 2 * n ≤ s) :
    iwaniecGEven n s = 0 := by
  cases n with
  | zero =>
      rw [iwaniecGEven_zero]
      apply iwaniecGTwo_eq_zero_of_four_le
      simpa using hboundary
  | succ n =>
      apply iwaniecGEven_succ_eq_zero n
      push_cast at hboundary ⊢
      ring_nf at hboundary ⊢
      exact hboundary

theorem iwaniecGOdd_eq_zero_of_boundary
    (n : Nat) {s : Real} (hboundary : (5 : Real) + 2 * n ≤ s) :
    iwaniecGOdd n s = 0 :=
  iwaniecGOdd_eq_zero n hboundary

theorem iwaniecGTwo_nonneg
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    0 ≤ iwaniecGTwo s := by
  rw [iwaniecGTwo_eq hlower hupper]
  have hden : 0 < s - 1 := by linarith
  have hx : 0 < (3 : Real) / (s - 1) := div_pos (by norm_num) hden
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : ((3 : Real) / (s - 1))⁻¹ = (s - 1) / 3 := by
    field_simp
  rw [hinv] at hlog
  nlinarith

theorem iwaniecGTwo_nonneg_of_two_le
    {s : Real} (hs : 2 ≤ s) :
    0 ≤ iwaniecGTwo s := by
  by_cases hupper : s ≤ 4
  · exact iwaniecGTwo_nonneg hs hupper
  · rw [iwaniecGTwo_eq_zero_of_four_le (by linarith)]

theorem iwaniecGOdd_nonneg_of_even_nonneg
    (n : Nat)
    (heven : ∀ s : Real, 2 ≤ s → 0 ≤ iwaniecGEven n s) :
    ∀ s : Real, 1 ≤ s → 0 ≤ iwaniecGOdd n s := by
  intro s hs
  by_cases hthree : s ≤ 3
  · rw [iwaniecGOdd_of_le_three n hthree]
    have hn : (0 : Real) ≤ n := by positivity
    have hupper : (3 : Real) ≤ 5 + 2 * (n : Real) := by linarith
    rw [iwaniecGOdd_of_three_le n (le_refl 3) hupper]
    apply intervalIntegral.integral_nonneg hupper
    intro t ht
    have htDen : 0 < t - 1 := by linarith [ht.1]
    exact div_nonneg (heven (t - 1) (by linarith [ht.1])) (le_of_lt htDen)
  · have hlower : 3 ≤ s := le_of_not_ge hthree
    by_cases hupper : s ≤ 5 + 2 * (n : Real)
    · rw [iwaniecGOdd_of_three_le n hlower hupper]
      apply intervalIntegral.integral_nonneg hupper
      intro t ht
      have htDen : 0 < t - 1 := by linarith [ht.1]
      exact div_nonneg (heven (t - 1) (by linarith [ht.1])) (le_of_lt htDen)
    · rw [iwaniecGOdd_eq_zero n (le_of_not_ge hupper)]

theorem iwaniecGEven_succ_nonneg_of_odd_nonneg
    (n : Nat)
    (hodd : ∀ s : Real, 1 ≤ s → 0 ≤ iwaniecGOdd n s) :
    ∀ s : Real, 2 ≤ s → 0 ≤ iwaniecGEven (n + 1) s := by
  intro s hs
  by_cases hupper : s ≤ 6 + 2 * (n : Real)
  · rw [iwaniecGEven_succ n hupper]
    apply intervalIntegral.integral_nonneg hupper
    intro t ht
    have htDen : 0 < t - 1 := by linarith [ht.1]
    exact div_nonneg (hodd (t - 1) (by linarith [ht.1])) (le_of_lt htDen)
  · rw [iwaniecGEven_succ_eq_zero n (le_of_not_ge hupper)]

theorem iwaniecGEven_GOdd_nonneg (n : Nat) :
    (∀ s : Real, 2 ≤ s → 0 ≤ iwaniecGEven n s) ∧
      (∀ s : Real, 1 ≤ s → 0 ≤ iwaniecGOdd n s) := by
  induction n with
  | zero =>
      have heven : ∀ s : Real, 2 ≤ s → 0 ≤ iwaniecGEven 0 s := by
        intro s hs
        rw [iwaniecGEven_zero]
        exact iwaniecGTwo_nonneg_of_two_le hs
      exact ⟨heven, iwaniecGOdd_nonneg_of_even_nonneg 0 heven⟩
  | succ n ih =>
      have heven := iwaniecGEven_succ_nonneg_of_odd_nonneg n ih.2
      exact ⟨heven, iwaniecGOdd_nonneg_of_even_nonneg (n + 1) heven⟩

theorem iwaniecGEven_nonneg (n : Nat) {s : Real} (hs : 2 ≤ s) :
    0 ≤ iwaniecGEven n s :=
  (iwaniecGEven_GOdd_nonneg n).1 s hs

theorem iwaniecGOdd_nonneg (n : Nat) {s : Real} (hs : 1 ≤ s) :
    0 ≤ iwaniecGOdd n s :=
  (iwaniecGEven_GOdd_nonneg n).2 s hs

theorem iwaniecGTwo_le_three_mul_log_three
    {s : Real} (hlower : 2 ≤ s) :
    iwaniecGTwo s ≤ 3 * Real.log 3 := by
  by_cases hupper : s ≤ 4
  · rw [iwaniecGTwo_eq hlower hupper]
    have hden : 0 < s - 1 := by linarith
    have hratioPos : 0 < (3 : Real) / (s - 1) :=
      div_pos (by norm_num) hden
    have hratio : (3 : Real) / (s - 1) ≤ 3 := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hlog : Real.log ((3 : Real) / (s - 1)) ≤ Real.log 3 :=
      Real.strictMonoOn_log.monotoneOn hratioPos (by norm_num) hratio
    linarith
  · rw [iwaniecGTwo_eq_zero_of_four_le (by linarith)]
    have : (0 : Real) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity

def iwaniecEvenSievePartialSum (m : Nat) (s : Real) : Real :=
  ∑ n ∈ Finset.range m, iwaniecGEven n s

def iwaniecOddSievePartialSum (m : Nat) (s : Real) : Real :=
  ∑ n ∈ Finset.range m, iwaniecGOdd n s

theorem iwaniecEvenSievePartialSum_nonneg
    (m : Nat) {s : Real} (hs : 2 ≤ s) :
    0 ≤ iwaniecEvenSievePartialSum m s := by
  unfold iwaniecEvenSievePartialSum
  exact Finset.sum_nonneg fun n _hn => iwaniecGEven_nonneg n hs

theorem iwaniecOddSievePartialSum_nonneg
    (m : Nat) {s : Real} (hs : 1 ≤ s) :
    0 ≤ iwaniecOddSievePartialSum m s := by
  unfold iwaniecOddSievePartialSum
  exact Finset.sum_nonneg fun n _hn => iwaniecGOdd_nonneg n hs

theorem iwaniecEvenSievePartialSum_mono
    {left right : Nat} (h : left ≤ right) {s : Real} (hs : 2 ≤ s) :
    iwaniecEvenSievePartialSum left s ≤
      iwaniecEvenSievePartialSum right s := by
  unfold iwaniecEvenSievePartialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro n _hn _hnot
    exact iwaniecGEven_nonneg n hs

theorem iwaniecOddSievePartialSum_mono
    {left right : Nat} (h : left ≤ right) {s : Real} (hs : 1 ≤ s) :
    iwaniecOddSievePartialSum left s ≤
      iwaniecOddSievePartialSum right s := by
  unfold iwaniecOddSievePartialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro n _hn _hnot
    exact iwaniecGOdd_nonneg n hs

noncomputable def iwaniecEvenSieveSeries (s : Real) : Real :=
  ∑' n : Nat, iwaniecGEven n s

noncomputable def iwaniecOddSieveSeries (s : Real) : Real :=
  ∑' n : Nat, iwaniecGOdd n s

def iwaniecLowerSieveFunction (s : Real) : Real :=
  if 2 ≤ s ∧ s ≤ 4 then
    s - 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1)
  else 0

def iwaniecUpperSieveFunction (s : Real) : Real :=
  if 3 ≤ s ∧ s ≤ 5 then
    s - 6 + 2 * Real.exp Real.eulerMascheroniConstant *
      (1 - ∫ x in (1 : Real)..(s - 2), Real.log x / (x + 1))
  else 0

def iwaniecLowerSieveGain (s : Real) : Real :=
  1 - iwaniecLowerSieveFunction s / s

theorem iwaniecLowerSieveGain_eq
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecLowerSieveGain s =
      2 * Real.exp Real.eulerMascheroniConstant *
        Real.log (s - 1) / s := by
  have hs : s ≠ 0 := by linarith
  unfold iwaniecLowerSieveGain iwaniecLowerSieveFunction
  rw [if_pos ⟨hlower, hupper⟩]
  field_simp
  ring

theorem iwaniecLowerSieveGain_pos
    {s : Real} (hlower : 2 < s) (hupper : s ≤ 4) :
    0 < iwaniecLowerSieveGain s := by
  rw [iwaniecLowerSieveGain_eq hlower.le hupper]
  have hlog : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
  positivity

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveFunctionBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPsi (s : Real) : Real :=
  s⁻¹ * Real.exp (s - 3) *
    (1 + 3 * Real.log (3 / (s - 1)))

def iwaniecPhi (s : Real) : Real :=
  3 * s / (s - 1) ^ 2 -
    (1 + 3 * Real.log (3 / (s - 1)))

theorem log_three_halves_lt_five_twelfths :
    Real.log ((3 : Real) / 2) < 5 / 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hbound := Real.exp_bound
    (x := (5 : Real) / 12) (by norm_num : |(5 : Real) / 12| ≤ 1)
    (n := 4) (by norm_num)
  have hlower := (abs_sub_le_iff.mp hbound).2
  norm_num [Finset.sum_range_succ] at hlower ⊢
  linarith

theorem iwaniecPhi_three_pos : 0 < iwaniecPhi 3 := by
  unfold iwaniecPhi
  rw [show (3 : Real) / (3 - 1) = 3 / 2 by norm_num]
  have hlog := log_three_halves_lt_five_twelfths
  norm_num
  linarith

theorem hasDerivAt_iwaniecPhi
    {s : Real} (hs : s ≠ 1) :
    HasDerivAt iwaniecPhi (3 * s * (s - 3) / (s - 1) ^ 3) s := by
  have hsub : HasDerivAt (fun x : Real => x - 1) 1 s :=
    (hasDerivAt_id s).sub_const 1
  have hden : HasDerivAt (fun x : Real => (x - 1) ^ 2)
      (2 * (s - 1)) s := by
    convert hsub.pow 2 using 1 <;> ring
  have hnum : HasDerivAt (fun x : Real => 3 * x) 3 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 3
  have hfrac := hnum.div hden (pow_ne_zero 2 (sub_ne_zero.mpr hs))
  have hinner : HasDerivAt (fun x : Real => 3 / (x - 1))
      (-3 / (s - 1) ^ 2) s := by
    convert (hasDerivAt_const s (3 : Real)).div hsub
      (sub_ne_zero.mpr hs) using 1 <;> field_simp <;> ring
  have hinnerNe : (3 : Real) / (s - 1) ≠ 0 :=
    div_ne_zero (by norm_num) (sub_ne_zero.mpr hs)
  have hlog : HasDerivAt (fun x : Real => Real.log (3 / (x - 1)))
      (((3 : Real) / (s - 1))⁻¹ * (-3 / (s - 1) ^ 2)) s :=
    by
      simpa [div_eq_mul_inv, mul_comm] using hinner.log hinnerNe
  have hbracket : HasDerivAt
      (fun x : Real => 1 + 3 * Real.log (3 / (x - 1)))
      (3 * (((3 : Real) / (s - 1))⁻¹ * (-3 / (s - 1) ^ 2))) s := by
    convert (hasDerivAt_const s (1 : Real)).add
      (hlog.const_mul 3) using 1 <;> ring
  unfold iwaniecPhi
  convert hfrac.sub hbracket using 1 <;> field_simp <;> ring

theorem iwaniecPhi_continuousOn_Icc
    {a b : Real} (ha : 1 < a) :
    ContinuousOn iwaniecPhi (Set.Icc a b) := by
  intro s hs
  exact (hasDerivAt_iwaniecPhi (by linarith [hs.1])).continuousAt.continuousWithinAt

theorem iwaniecPhi_antitoneOn_two_three :
    AntitoneOn iwaniecPhi (Set.Icc (2 : Real) 3) := by
  let slope := fun s : Real => 3 * s * (s - 3) / (s - 1) ^ 3
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (2 : Real) 3)
    (iwaniecPhi_continuousOn_Icc (by norm_num))
  · intro s hs
    have hs' : s ∈ Set.Icc (2 : Real) 3 := interior_subset hs
    exact (hasDerivAt_iwaniecPhi (by linarith [hs'.1])).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Set.Icc (2 : Real) 3 := interior_subset hs
    change 3 * s * (s - 3) / (s - 1) ^ 3 ≤ 0
    have hsPos : 0 ≤ s := by linarith [hs'.1]
    have hsubPos : 0 < s - 1 := by linarith [hs'.1]
    have hden : 0 < (s - 1) ^ 3 := pow_pos hsubPos _
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hsPos)
        (by linarith [hs'.2]))
      (le_of_lt hden)

theorem iwaniecPhi_monotoneOn_three_four :
    MonotoneOn iwaniecPhi (Set.Icc (3 : Real) 4) := by
  let slope := fun s : Real => 3 * s * (s - 3) / (s - 1) ^ 3
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (3 : Real) 4)
    (iwaniecPhi_continuousOn_Icc (by norm_num))
  · intro s hs
    have hs' : s ∈ Set.Icc (3 : Real) 4 := interior_subset hs
    exact (hasDerivAt_iwaniecPhi (by linarith [hs'.1])).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Set.Icc (3 : Real) 4 := interior_subset hs
    change 0 ≤ 3 * s * (s - 3) / (s - 1) ^ 3
    have hsPos : 0 ≤ s := by linarith [hs'.1]
    have hdiff : 0 ≤ s - 3 := by linarith [hs'.1]
    have hden : 0 ≤ (s - 1) ^ 3 := pow_nonneg (by linarith [hs'.1]) _
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsPos) hdiff) hden

theorem iwaniecPhi_three_le
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecPhi 3 ≤ iwaniecPhi s := by
  by_cases hs : s ≤ 3
  · exact iwaniecPhi_antitoneOn_two_three
      ⟨hlower, hs⟩ ⟨by norm_num, by norm_num⟩ hs
  · exact iwaniecPhi_monotoneOn_three_four
      ⟨by norm_num, by norm_num⟩ ⟨le_of_not_ge hs, hupper⟩ (le_of_not_ge hs)

theorem iwaniecPhi_pos
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    0 < iwaniecPhi s :=
  iwaniecPhi_three_pos.trans_le (iwaniecPhi_three_le hlower hupper)

theorem hasDerivAt_iwaniecPsi
    {s : Real} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    HasDerivAt iwaniecPsi
      (-Real.exp (s - 3) * (s - 1) / s ^ 2 * iwaniecPhi s) s := by
  have hsub : HasDerivAt (fun x : Real => x - 1) 1 s :=
    (hasDerivAt_id s).sub_const 1
  have hinner : HasDerivAt (fun x : Real => 3 / (x - 1))
      (-3 / (s - 1) ^ 2) s := by
    convert (hasDerivAt_const s (3 : Real)).div hsub
      (sub_ne_zero.mpr hs1) using 1 <;> field_simp <;> ring
  have hinnerNe : (3 : Real) / (s - 1) ≠ 0 :=
    div_ne_zero (by norm_num) (sub_ne_zero.mpr hs1)
  have hlog : HasDerivAt (fun x : Real => Real.log (3 / (x - 1)))
      (((3 : Real) / (s - 1))⁻¹ * (-3 / (s - 1) ^ 2)) s := by
    simpa [div_eq_mul_inv, mul_comm] using hinner.log hinnerNe
  have hbracket : HasDerivAt
      (fun x : Real => 1 + 3 * Real.log (3 / (x - 1)))
      (3 * (((3 : Real) / (s - 1))⁻¹ * (-3 / (s - 1) ^ 2))) s := by
    convert (hasDerivAt_const s (1 : Real)).add
      (hlog.const_mul 3) using 1 <;> ring
  have hinv : HasDerivAt (fun x : Real => x⁻¹) (-(s⁻¹ ^ 2)) s := by
    simpa [id_eq, div_eq_mul_inv] using! (hasDerivAt_id s).inv hs0
  have hexp : HasDerivAt (fun x : Real => Real.exp (x - 3))
      (Real.exp (s - 3)) s := by
    simpa using ((hasDerivAt_id s).sub_const 3).exp
  unfold iwaniecPsi iwaniecPhi
  convert (hinv.mul hexp).mul hbracket using 1 <;>
    simp only [Pi.mul_apply, id_eq] <;> field_simp <;> ring

theorem iwaniecPsi_continuousOn_two_four :
    ContinuousOn iwaniecPsi (Set.Icc (2 : Real) 4) := by
  intro s hs
  exact (hasDerivAt_iwaniecPsi (by linarith [hs.1])
    (by linarith [hs.1])).continuousAt.continuousWithinAt

theorem iwaniecPsi_strictAntiOn_two_four :
    StrictAntiOn iwaniecPsi (Set.Icc (2 : Real) 4) := by
  let slope := fun s : Real =>
    -Real.exp (s - 3) * (s - 1) / s ^ 2 * iwaniecPhi s
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (2 : Real) 4)
    iwaniecPsi_continuousOn_two_four
  · intro s hs
    have hs' : s ∈ Set.Icc (2 : Real) 4 := interior_subset hs
    exact (hasDerivAt_iwaniecPsi (by linarith [hs'.1])
      (by linarith [hs'.1])).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Set.Icc (2 : Real) 4 := interior_subset hs
    change -Real.exp (s - 3) * (s - 1) / s ^ 2 * iwaniecPhi s < 0
    have hphi := iwaniecPhi_pos hs'.1 hs'.2
    have hsub : 0 < s - 1 := by linarith [hs'.1]
    have hsSq : 0 < s ^ 2 := sq_pos_of_pos (by linarith [hs'.1])
    have hcoeff : -Real.exp (s - 3) * (s - 1) / s ^ 2 < 0 := by
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) hsub) hsSq
    exact mul_neg_of_neg_of_pos hcoeff hphi

/-- Iwaniec 1971, Lemma 3. -/
theorem iwaniecPsi_le_two
    {s : Real} (hlower : 2 ≤ s) (hupper : s ≤ 4) :
    iwaniecPsi s ≤ iwaniecPsi 2 := by
  exact iwaniecPsi_strictAntiOn_two_four.antitoneOn
    ⟨by norm_num, by norm_num⟩ ⟨hlower, hupper⟩ hlower

theorem iwaniecPsi_two :
    iwaniecPsi 2 =
      Real.exp (-1) / 2 * (1 + 3 * Real.log 3) := by
  unfold iwaniecPsi
  rw [show (2 : Real)⁻¹ = 1 / 2 by norm_num,
    show (2 : Real) - 3 = -1 by norm_num,
    show (3 : Real) / (2 - 1) = 3 by norm_num]
  ring

def iwaniecContractionA : Real :=
  Real.exp 1 / 3 * iwaniecPsi 2

theorem iwaniecContractionA_eq :
    iwaniecContractionA = (1 + 3 * Real.log 3) / 6 := by
  rw [iwaniecContractionA, iwaniecPsi_two, Real.exp_neg]
  have hexp : Real.exp (1 : Real) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

theorem log_three_lt_eleven_tenths :
    Real.log 3 < (11 : Real) / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hbound := Real.exp_bound
    (x := (11 : Real) / 20) (by norm_num : |(11 : Real) / 20| ≤ 1)
    (n := 6) (by norm_num)
  have hlower := (abs_sub_le_iff.mp hbound).2
  norm_num [Finset.sum_range_succ] at hlower
  have hhalf : (1733 : Real) / 1000 < Real.exp ((11 : Real) / 20) := by
    linarith
  have hhalfPos := Real.exp_pos ((11 : Real) / 20)
  calc
    (3 : Real) < ((1733 : Real) / 1000) ^ 2 := by norm_num
    _ < (Real.exp ((11 : Real) / 20)) ^ 2 := by nlinarith
    _ = Real.exp ((11 : Real) / 10) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      norm_num

/-- The numerical contraction in Iwaniec 1971, Lemma 4. -/
theorem iwaniecContractionA_lt_eighteen_twentyfive :
    iwaniecContractionA < (18 : Real) / 25 := by
  rw [iwaniecContractionA_eq]
  have hlog := log_three_lt_eleven_tenths
  linarith

theorem iwaniecContractionA_nonneg : 0 ≤ iwaniecContractionA := by
  rw [iwaniecContractionA_eq]
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  positivity

theorem iwaniecContractionA_lt_one : iwaniecContractionA < 1 :=
  iwaniecContractionA_lt_eighteen_twentyfive.trans (by norm_num)

theorem exp_one_lt_eleven_fourths :
    Real.exp 1 < (11 : Real) / 4 := by
  have hupper := Real.exp_bound'
    (x := (1 : Real)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ] at hupper ⊢
  linarith

theorem one_lt_log_three : (1 : Real) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact exp_one_lt_eleven_fourths.trans (by norm_num)

theorem two_thirds_lt_iwaniecContractionA :
    (2 : Real) / 3 < iwaniecContractionA := by
  rw [iwaniecContractionA_eq]
  have hlog := one_lt_log_three
  linarith

theorem exp_one_sq_div_twelve_lt_iwaniecContractionA :
    Real.exp 1 ^ 2 / 12 < iwaniecContractionA := by
  have hePos := Real.exp_pos (1 : Real)
  have heUpper := exp_one_lt_eleven_fourths
  have hsquare : Real.exp 1 ^ 2 < 8 := by nlinarith
  have hratio : Real.exp 1 ^ 2 / 12 < (2 : Real) / 3 := by linarith
  exact hratio.trans two_thirds_lt_iwaniecContractionA

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveFunctionRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


theorem iwaniecGTwo_continuousOn :
    ContinuousOn iwaniecGTwo (Set.Icc (2 : Real) 4) := by
  let formula := fun s : Real => 3 * Real.log (3 / (s - 1)) + s - 4
  have hformula : ContinuousOn formula (Set.Icc (2 : Real) 4) := by
    intro s hs
    have hden : s - 1 ≠ 0 := by linarith [hs.1]
    have hsub : HasDerivAt (fun x : Real => x - 1) 1 s :=
      (hasDerivAt_id s).sub_const 1
    have hinner : HasDerivAt (fun x : Real => 3 / (x - 1))
        (-3 / (s - 1) ^ 2) s := by
      convert (hasDerivAt_const s (3 : Real)).div hsub hden using 1 <;>
        field_simp <;> ring
    have hinnerNe : (3 : Real) / (s - 1) ≠ 0 :=
      div_ne_zero (by norm_num) hden
    have hlog := hinner.log hinnerNe
    have hderiv := ((hlog.const_mul 3).add (hasDerivAt_id s)).sub_const 4
    exact hderiv.continuousAt.continuousWithinAt
  apply hformula.congr
  intro s hs
  exact iwaniecGTwo_eq hs.1 hs.2

theorem iwaniecGEven_zero_continuousOn :
    ContinuousOn (iwaniecGEven 0) (Set.Icc (2 : Real) 4) := by
  apply iwaniecGTwo_continuousOn.congr
  intro s _hs
  exact iwaniecGEven_zero s

theorem iwaniecGOdd_continuousOn_of_even
    (n : Nat)
    (heven : ContinuousOn (iwaniecGEven n)
      (Set.Icc (2 : Real) (4 + 2 * n))) :
    ContinuousOn (iwaniecGOdd n)
      (Set.Icc (1 : Real) (5 + 2 * n)) := by
  let upper : Real := 5 + 2 * n
  let integrand := fun t : Real => iwaniecGEven n (t - 1) / (t - 1)
  let primitive := fun s : Real => ∫ t in s..upper, integrand t
  have hshift : ContinuousOn (fun t : Real => iwaniecGEven n (t - 1))
      (Set.Icc (3 : Real) upper) := by
    have hsub : ContinuousOn (fun t : Real => t - 1)
        (Set.Icc (3 : Real) upper) := by fun_prop
    apply heven.comp hsub
    intro t ht
    change t - 1 ∈ Set.Icc (2 : Real) (4 + 2 * n)
    constructor
    · linarith [ht.1]
    · dsimp [upper] at ht ⊢
      linarith [ht.2]
  have hintegrand : ContinuousOn integrand (Set.Icc (3 : Real) upper) := by
    dsimp [integrand]
    have hsub : ContinuousOn (fun t : Real => t - 1)
        (Set.Icc (3 : Real) upper) := by fun_prop
    apply hshift.div hsub
    intro t ht
    change t - 1 ≠ 0
    linarith [ht.1]
  have hint : IntegrableOn integrand (Set.Icc (3 : Real) upper) :=
    hintegrand.integrableOn_Icc
  have hprimitive : ContinuousOn primitive (Set.Icc (3 : Real) upper) := by
    dsimp [primitive]
    have hn : (0 : Real) ≤ n := by positivity
    have hle : (3 : Real) ≤ upper := by
      dsimp [upper]
      linarith
    have hp := continuousOn_primitive_interval_left
      (a := (3 : Real)) (b := upper)
      (by simpa [Set.uIcc_of_le hle] using hint)
    simpa [Set.uIcc_of_le hle] using hp
  let simple := fun s : Real => if s ≤ 3 then primitive 3 else primitive s
  have hsimple : ContinuousOn simple (Set.Icc (1 : Real) upper) := by
    dsimp [simple]
    apply ContinuousOn.if (p := fun s : Real => s ≤ 3)
    · intro s hs
      have hsFrontier : s ∈ frontier (Set.Iic (3 : Real)) := by
        have hset : {s : Real | s ≤ 3} = Set.Iic 3 := by ext; simp
        simpa [hset] using hs.2
      have hsEq : s = 3 := by
        simpa using frontier_Iic_subset (3 : Real) hsFrontier
      subst s
      rfl
    · exact continuousOn_const
    · apply hprimitive.mono
      intro s hs
      have hsDomain := hs.1
      have hsLower : 3 ≤ s := by
        have hsClosure : s ∈ closure {s : Real | ¬s ≤ 3} := hs.2
        have hset : {s : Real | ¬s ≤ 3} = Set.Ioi 3 := by ext; simp
        rw [hset, closure_Ioi] at hsClosure
        exact hsClosure
      exact ⟨hsLower, hsDomain.2⟩
  apply hsimple.congr
  intro s hs
  dsimp [simple, primitive, upper, integrand]
  by_cases hthree : s ≤ 3
  · rw [if_pos hthree, iwaniecGOdd_of_le_three n hthree]
    exact iwaniecGOdd_of_three_le n (le_refl 3) (by
      dsimp [upper] at hs ⊢
      linarith [hs.2])
  · rw [if_neg hthree]
    exact iwaniecGOdd_of_three_le n (le_of_not_ge hthree) hs.2

theorem iwaniecGEven_succ_continuousOn_of_odd
    (n : Nat)
    (hodd : ContinuousOn (iwaniecGOdd n)
      (Set.Icc (1 : Real) (5 + 2 * n))) :
    ContinuousOn (iwaniecGEven (n + 1))
      (Set.Icc (2 : Real) (6 + 2 * n)) := by
  let upper : Real := 6 + 2 * n
  let integrand := fun t : Real => iwaniecGOdd n (t - 1) / (t - 1)
  let primitive := fun s : Real => ∫ t in s..upper, integrand t
  have hshift : ContinuousOn (fun t : Real => iwaniecGOdd n (t - 1))
      (Set.Icc (2 : Real) upper) := by
    have hsub : ContinuousOn (fun t : Real => t - 1)
        (Set.Icc (2 : Real) upper) := by fun_prop
    apply hodd.comp hsub
    intro t ht
    change t - 1 ∈ Set.Icc (1 : Real) (5 + 2 * n)
    constructor
    · linarith [ht.1]
    · dsimp [upper] at ht ⊢
      linarith [ht.2]
  have hintegrand : ContinuousOn integrand (Set.Icc (2 : Real) upper) := by
    dsimp [integrand]
    have hsub : ContinuousOn (fun t : Real => t - 1)
        (Set.Icc (2 : Real) upper) := by fun_prop
    apply hshift.div hsub
    intro t ht
    change t - 1 ≠ 0
    linarith [ht.1]
  have hint : IntegrableOn integrand (Set.Icc (2 : Real) upper) :=
    hintegrand.integrableOn_Icc
  have hprimitive : ContinuousOn primitive (Set.Icc (2 : Real) upper) := by
    dsimp [primitive]
    have hn : (0 : Real) ≤ n := by positivity
    have hle : (2 : Real) ≤ upper := by
      dsimp [upper]
      linarith
    have hp := continuousOn_primitive_interval_left
      (a := (2 : Real)) (b := upper)
      (by simpa [Set.uIcc_of_le hle] using hint)
    simpa [Set.uIcc_of_le hle] using hp
  apply hprimitive.congr
  intro s hs
  dsimp [primitive, upper, integrand]
  exact iwaniecGEven_succ n hs.2

theorem iwaniecGEven_GOdd_continuousOn (n : Nat) :
    ContinuousOn (iwaniecGEven n)
        (Set.Icc (2 : Real) (4 + 2 * n)) ∧
      ContinuousOn (iwaniecGOdd n)
        (Set.Icc (1 : Real) (5 + 2 * n)) := by
  induction n with
  | zero =>
      have heven : ContinuousOn (iwaniecGEven 0)
          (Set.Icc (2 : Real) (4 + 2 * (0 : Nat))) := by
        simpa using iwaniecGEven_zero_continuousOn
      exact ⟨heven, iwaniecGOdd_continuousOn_of_even 0 heven⟩
  | succ n ih =>
      have heven := iwaniecGEven_succ_continuousOn_of_odd n ih.2
      have heven' : ContinuousOn (iwaniecGEven (n + 1))
          (Set.Icc (2 : Real) (4 + 2 * ((n + 1 : Nat) : Real))) := by
        rw [Nat.cast_add, Nat.cast_one]
        convert heven using 1 <;> ring
      exact ⟨heven', iwaniecGOdd_continuousOn_of_even (n + 1) heven'⟩

theorem iwaniecGEven_intervalIntegrable
    (n : Nat) : IntervalIntegrable (iwaniecGEven n) volume
      (2 : Real) (4 + 2 * n) :=
  by
    have hn : (0 : Real) ≤ n := by positivity
    have hle : (2 : Real) ≤ 4 + 2 * (n : Real) := by linarith
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hle] using (iwaniecGEven_GOdd_continuousOn n).1

theorem iwaniecGOdd_intervalIntegrable
    (n : Nat) : IntervalIntegrable (iwaniecGOdd n) volume
      (1 : Real) (5 + 2 * n) :=
  by
    have hn : (0 : Real) ≤ n := by positivity
    have hle : (1 : Real) ≤ 5 + 2 * (n : Real) := by linarith
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hle] using (iwaniecGEven_GOdd_continuousOn n).2

end

end Erdos1212Kernel
end
