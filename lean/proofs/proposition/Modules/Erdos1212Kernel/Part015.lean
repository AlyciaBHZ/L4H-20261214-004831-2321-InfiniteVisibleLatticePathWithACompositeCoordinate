import Erdos1212Kernel.Part014
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros

/- Erdos1212Kernel.TaoLittlewoodScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Strip width attached to the first oscillatory dyadic scale.  This
normalization makes the small-scale loss exactly `log T`. -/
def taoLittlewoodWidth (T : Real) (R : Nat) : Real :=
  Real.log (Real.log T) / ((R : Real) * Real.log 2)

theorem taoLittlewoodWidth_pos {T : Real} {R : Nat}
    (hL : 1 < Real.log T) (hR : 1 ≤ R) :
    0 < taoLittlewoodWidth T R := by
  unfold taoLittlewoodWidth
  exact div_pos (Real.log_pos hL)
    (mul_pos (by exact_mod_cast hR) (Real.log_pos (by norm_num)))

theorem taoLittlewood_scale_rpow {T : Real} {R : Nat}
    (hL : 1 < Real.log T) (hR : 1 ≤ R) :
    (((2 ^ R : Nat) : Real)) ^ (taoLittlewoodWidth T R) = Real.log T := by
  have hbase : (0 : Real) < ((2 ^ R : Nat) : Real) := by positivity
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hlog2 : (0 : Real) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos hbase]
  have hlogbase : Real.log (((2 ^ R : Nat) : Real)) = (R : Real) * Real.log 2 := by
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_pow]
  rw [hlogbase]
  unfold taoLittlewoodWidth
  have hcancel : (R : Real) * Real.log 2 *
      (Real.log (Real.log T) / ((R : Real) * Real.log 2)) =
        Real.log (Real.log T) := by
    field_simp
  rw [hcancel]
  exact Real.exp_log (by linarith)

theorem taoExplicitDecayExponent_two_pow {T : Real} {R : Nat}
    (hR : 1 ≤ R) :
    taoExplicitDecayExponent T (((2 ^ R : Nat) : Real)) =
      1 / (4 * T ^ (1 / (R : Real))) := by
  have hr : (0 : Real) < R := by exact_mod_cast hR
  have hlog2 : (0 : Real) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbase : Real.log (((2 ^ R : Nat) : Real)) = (R : Real) * Real.log 2 := by
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_pow]
  unfold taoExplicitDecayExponent
  rw [hlogbase]
  congr 3
  field_simp

/-- A lower bound `R >= 8 log T / log log T` makes the van der Corput
decay threshold dominate the attached Littlewood strip width.  The last
hypothesis is a single real-variable large-`T` inequality, separated from
the dyadic and exponential-sum consumers. -/
theorem taoLittlewoodWidth_le_explicitDecay {T : Real} {R : Nat}
    (hT : 1 < T) (hL : 1 < Real.log T) (hR : 1 ≤ R)
    (hRlow : 8 * Real.log T / Real.log (Real.log T) ≤ (R : Real))
    (hlarge :
      Real.log (Real.log T) ^ 2 /
          (8 * Real.log 2 * Real.log T) ≤
        1 / (4 * (Real.log T) ^ (1 / 8 : Real))) :
    taoLittlewoodWidth T R ≤
      taoExplicitDecayExponent T (((2 ^ R : Nat) : Real)) := by
  let L : Real := Real.log T
  let l : Real := Real.log L
  let r : Real := R
  have hLp : 0 < L := by unfold L; linarith
  have hlp : 0 < l := by unfold l; exact Real.log_pos hL
  have hrp : 0 < r := by unfold r; exact_mod_cast hR
  have hlog2 : (0 : Real) < Real.log 2 := Real.log_pos (by norm_num)
  have hdenOrder : 8 * L * Real.log 2 / l ≤ r * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hRlow hlog2.le
    dsimp only [L, l, r] at h ⊢
    convert h using 1 <;> ring
  have hdenLow : 0 < 8 * L * Real.log 2 / l := by positivity
  have hwidthFirst : l / (r * Real.log 2) ≤ l / (8 * L * Real.log 2 / l) :=
    div_le_div_of_nonneg_left hlp.le hdenLow hdenOrder
  have hquotient : l / (8 * L * Real.log 2 / l) =
      l ^ 2 / (8 * Real.log 2 * L) := by
    field_simp
  have hwidthUpper : taoLittlewoodWidth T R ≤
      1 / (4 * L ^ (1 / 8 : Real)) := by
    unfold taoLittlewoodWidth
    dsimp only [L, l, r] at hwidthFirst hlarge ⊢
    rw [hquotient] at hwidthFirst
    exact hwidthFirst.trans hlarge
  have hlogRatio : L / r ≤ l / 8 := by
    have hcross : 8 * L ≤ r * l := by
      have := (div_le_iff₀ hlp).mp (show 8 * L / l ≤ r by
        simpa only [L, l, r] using hRlow)
      nlinarith
    exact (div_le_iff₀ hrp).2 (by nlinarith)
  have hpow : T ^ (1 / r) ≤ L ^ (1 / 8 : Real) := by
    have hexp : (1 / r) * L ≤ (1 / 8 : Real) * l := by
      calc
        (1 / r) * L = L / r := by ring
        _ ≤ l / 8 := hlogRatio
        _ = (1 / 8 : Real) * l := by ring
    rw [Real.rpow_def_of_pos (by linarith : 0 < T), Real.rpow_def_of_pos hLp]
    apply Real.exp_le_exp.mpr
    have hlogT : Real.log T = L := rfl
    have hlogL : Real.log L = l := rfl
    rw [hlogT, hlogL]
    simpa only [mul_comm] using hexp
  have hrecip : 1 / (4 * L ^ (1 / 8 : Real)) ≤
      1 / (4 * T ^ (1 / r)) := by
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by norm_num))
  rw [taoExplicitDecayExponent_two_pow hR]
  dsimp only [r] at hrecip
  exact hwidthUpper.trans hrecip

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodZetaBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The explicit Littlewood-strip consumer.  All exponential-sum and zeta
inputs have been discharged; only the elementary choice of the two dyadic
indices and a single large-frequency real inequality remain visible. -/
theorem riemannZeta_norm_le_littlewood_strip (t σ : Real) (R J : Nat)
    (hT : 1 < taoLogFrequency t)
    (hL : 1 < Real.log (taoLogFrequency t))
    (hR : 1 ≤ R) (hRJ : R ≤ J)
    (hTop : (((2 ^ J : Nat) : Real)) ≤ taoLogFrequency t)
    (hRlow :
      8 * Real.log (taoLogFrequency t) /
          Real.log (Real.log (taoLogFrequency t)) ≤ (R : Real))
    (hlarge :
      Real.log (Real.log (taoLogFrequency t)) ^ 2 /
          (8 * Real.log 2 * Real.log (taoLogFrequency t)) ≤
        1 / (4 * (Real.log (taoLogFrequency t)) ^ (1 / 8 : Real)))
    (hWidthOne : taoLittlewoodWidth (taoLogFrequency t) R < 1)
    (hσlower : 1 - taoLittlewoodWidth (taoLogFrequency t) R ≤ σ)
    (hσupper : σ ≤ 1) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (J : Real) * (Real.log (taoLogFrequency t) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
      (((2 ^ J : Nat) : Real)) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
      ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (((2 ^ J : Nat) : Real)) ^ (-σ) * (1 + 1 / σ) := by
  have ht : t ≠ 0 := by
    intro ht0
    subst t
    norm_num [taoLogFrequency] at hT
  have hwidthPos := taoLittlewoodWidth_pos hL hR
  have hσ0 : 0 < σ := by linarith
  have hwidthDecay : taoLittlewoodWidth (taoLogFrequency t) R ≤
      taoExplicitDecayExponent (taoLogFrequency t) (((2 ^ R : Nat) : Real)) :=
    taoLittlewoodWidth_le_explicitDecay hT hL hR hRlow hlarge
  have hstrip : 1 - σ ≤ taoLittlewoodWidth (taoLogFrequency t) R := by linarith
  have hzeta := riemannZeta_norm_le_of_dyadic_endpoint t σ R J ht hσ0 hσupper
    hR hRJ hT.le hTop (hstrip.trans hwidthDecay)
  have hbase : (1 : Real) ≤ ((2 ^ R : Nat) : Real) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero R (by norm_num)))
  have hsmall : (((2 ^ R : Nat) : Real)) ^ (1 - σ) ≤
      Real.log (taoLogFrequency t) := by
    calc
      (((2 ^ R : Nat) : Real)) ^ (1 - σ) ≤
          (((2 ^ R : Nat) : Real)) ^
            (taoLittlewoodWidth (taoLogFrequency t) R) :=
        Real.rpow_le_rpow_of_exponent_le hbase hstrip
      _ = Real.log (taoLogFrequency t) := taoLittlewood_scale_rpow hL hR
  have hJ : (0 : Real) ≤ J := by positivity
  have hmain : (J : Real) * ((((2 ^ R : Nat) : Real)) ^ (1 - σ) +
      (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) ≤
      (J : Real) * (Real.log (taoLogFrequency t) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) :=
    mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) hJ
  exact hzeta.trans (add_le_add (add_le_add hmain le_rfl) le_rfl)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodLargeScalar -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem tendsto_taoLittlewood_loglog_sq_div_log_rpow :
    Tendsto
      (fun T : Real =>
        Real.log (Real.log T) ^ 2 / (Real.log T) ^ (7 / 8 : Real))
      atTop (nhds 0) := by
  have hbase : Tendsto
      (fun L : Real => Real.log L ^ 2 / L ^ (7 / 8 : Real))
      atTop (nhds 0) :=
    by
      have h := (isLittleO_log_rpow_rpow_atTop 2
        (by norm_num : (0 : Real) < 7 / 8)).tendsto_div_nhds_zero
      apply Filter.Tendsto.congr' _ h
      exact Filter.Eventually.of_forall fun L => by
        change (Real.log L) ^ (2 : Real) / L ^ (7 / 8 : Real) =
          (Real.log L) ^ (2 : Nat) / L ^ (7 / 8 : Real)
        rw [Real.rpow_two]
  exact hbase.comp Real.tendsto_log_atTop

theorem eventually_taoLittlewood_large_scalar :
    ∀ᶠ T : Real in atTop,
      Real.log (Real.log T) ^ 2 /
          (8 * Real.log 2 * Real.log T) ≤
        1 / (4 * (Real.log T) ^ (1 / 8 : Real)) := by
  have hlog2 : (0 : Real) < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : ∀ᶠ T : Real in atTop,
      Real.log (Real.log T) ^ 2 / (Real.log T) ^ (7 / 8 : Real) ≤
        2 * Real.log 2 := by
    have h := (tendsto_order.1 tendsto_taoLittlewood_loglog_sq_div_log_rpow).2
      (2 * Real.log 2) (by positivity)
    exact h.mono fun T hT => hT.le
  filter_upwards [hratio, eventually_gt_atTop (Real.exp 1)] with T hratioT hT
  let L : Real := Real.log T
  let A : Real := Real.log L ^ 2
  have hLp : 0 < L := by
    unfold L
    exact Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans hT)
  have hL78 : 0 < L ^ (7 / 8 : Real) := by positivity
  have hL18 : 0 < L ^ (1 / 8 : Real) := by positivity
  have hprod : L ^ (7 / 8 : Real) * L ^ (1 / 8 : Real) = L := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hA : A ≤ (2 * Real.log 2) * L ^ (7 / 8 : Real) := by
    have := (div_le_iff₀ hL78).mp (show A / L ^ (7 / 8 : Real) ≤ 2 * Real.log 2 by
      simpa only [A, L] using hratioT)
    exact this
  have hmul : A * L ^ (1 / 8 : Real) ≤ (2 * Real.log 2) * L := by
    have := mul_le_mul_of_nonneg_right hA hL18.le
    rw [mul_assoc, hprod] at this
    exact this
  have hden1 : 0 < 8 * Real.log 2 * L := by positivity
  apply (div_le_iff₀ hden1).2
  have hrhs : 1 / (4 * L ^ (1 / 8 : Real)) * (8 * Real.log 2 * L) =
      (2 * Real.log 2 * L) / L ^ (1 / 8 : Real) := by
    field_simp
    ring
  rw [hrhs]
  apply (le_div_iff₀ hL18).2
  simpa only [A, L] using hmul

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodScaleChoice -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


def taoLittlewoodR (T : Real) : Nat :=
  Nat.ceil (8 * Real.log T / Real.log (Real.log T))

def taoLittlewoodJ (T : Real) : Nat :=
  Nat.floor (Real.log T / Real.log 2)

theorem taoLittlewoodR_lower (T : Real) :
    8 * Real.log T / Real.log (Real.log T) ≤ (taoLittlewoodR T : Real) := by
  exact Nat.le_ceil _

theorem taoLittlewoodJ_top {T : Real} (hT : 1 < T) :
    (((2 ^ taoLittlewoodJ T : Nat) : Real)) ≤ T := by
  let x : Real := Real.log T / Real.log 2
  have hx0 : 0 ≤ x := by
    unfold x
    exact div_nonneg (Real.log_nonneg hT.le) (Real.log_pos (by norm_num)).le
  have hJ : ((taoLittlewoodJ T : Nat) : Real) ≤ x := by
    unfold taoLittlewoodJ
    exact Nat.floor_le hx0
  have hpow : (2 : Real) ^ (taoLittlewoodJ T : Real) ≤ (2 : Real) ^ x :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ
  have hright : (2 : Real) ^ x = T := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold x
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hcancel : Real.log 2 * (Real.log T / Real.log 2) = Real.log T := by
      field_simp
    rw [hcancel, Real.exp_log (by linarith : 0 < T)]
  have hleft : (2 : Real) ^ (taoLittlewoodJ T : Real) =
      (((2 ^ taoLittlewoodJ T : Nat) : Real)) := by
    rw [Real.rpow_natCast]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  rwa [hleft, hright] at hpow

theorem taoLittlewoodJ_bottom {T : Real} (hT : 1 < T) :
    T / 2 < (((2 ^ taoLittlewoodJ T : Nat) : Real)) := by
  let x : Real := Real.log T / Real.log 2
  have hx0 : 0 ≤ x := by
    unfold x
    exact div_nonneg (Real.log_nonneg hT.le) (Real.log_pos (by norm_num)).le
  have hxJ : x < (taoLittlewoodJ T : Real) + 1 := by
    unfold taoLittlewoodJ
    exact Nat.lt_floor_add_one x
  have hpow : (2 : Real) ^ x <
      (2 : Real) ^ ((taoLittlewoodJ T : Real) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hxJ
  have hleft : (2 : Real) ^ x = T := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold x
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hcancel : Real.log 2 * (Real.log T / Real.log 2) = Real.log T := by
      field_simp
    rw [hcancel, Real.exp_log (by linarith : 0 < T)]
  have hright : (2 : Real) ^ ((taoLittlewoodJ T : Real) + 1) =
      2 * (((2 ^ taoLittlewoodJ T : Nat) : Real)) := by
    rw [Real.rpow_add (by norm_num : (0 : Real) < 2), Real.rpow_one,
      Real.rpow_natCast]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hleft, hright] at hpow
  linarith

theorem eventually_taoLittlewood_scale_separation :
    ∀ᶠ T : Real in atTop, taoLittlewoodR T ≤ taoLittlewoodJ T := by
  have hloglog : ∀ᶠ T : Real in atTop,
      16 * Real.log 2 ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (16 * Real.log 2)
  have hlog : ∀ᶠ T : Real in atTop,
      2 * Real.log 2 ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2)
  filter_upwards [hloglog, hlog, eventually_gt_atTop (Real.exp 1)] with T hll hL hT
  let L : Real := Real.log T
  let l : Real := Real.log L
  let x : Real := L / Real.log 2
  let a : Real := 8 * L / l
  have hLp : 0 < L := by unfold L; exact Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans hT)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : 0 < l := by
    unfold l L
    nlinarith
  have ha_half : a ≤ x / 2 := by
    unfold a
    apply (div_le_iff₀ hlp).2
    have hratio : 8 ≤ l / (2 * Real.log 2) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).2
      unfold l L
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hratio hLp.le
    unfold x
    convert hmul using 1 <;> field_simp <;> ring
  have hx2 : 2 ≤ x := by
    unfold x L
    exact (le_div_iff₀ hlog2).2 hL
  have ha : a ≤ x - 1 := ha_half.trans (by linarith)
  have hfloor : x - 1 < ((taoLittlewoodJ T : Nat) : Real) := by
    have h := Nat.lt_floor_add_one x
    unfold taoLittlewoodJ
    linarith
  apply (Nat.ceil_le).2
  change a ≤ ((taoLittlewoodJ T : Nat) : Real)
  unfold a
  exact ha.trans hfloor.le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodCanonical -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoLittlewoodR_one {T : Real} (hT : 1 < T)
    (hL : 1 < Real.log T) : 1 ≤ taoLittlewoodR T := by
  apply Nat.one_le_ceil_iff.mpr
  have hll : 0 < Real.log (Real.log T) := Real.log_pos hL
  positivity

theorem taoLittlewoodWidth_lt_one_of_large {T : Real}
    (hT : 1 < T) (hL : 1 < Real.log T)
    (hlarge :
      Real.log (Real.log T) ^ 2 /
          (8 * Real.log 2 * Real.log T) ≤
        1 / (4 * (Real.log T) ^ (1 / 8 : Real))) :
    taoLittlewoodWidth T (taoLittlewoodR T) < 1 := by
  have hR := taoLittlewoodR_one hT hL
  have hdecay := taoLittlewoodWidth_le_explicitDecay hT hL hR
    (taoLittlewoodR_lower T) hlarge
  rw [taoExplicitDecayExponent_two_pow hR] at hdecay
  have hr : (0 : Real) < taoLittlewoodR T := by exact_mod_cast hR
  have hpow : 1 ≤ T ^ (1 / (taoLittlewoodR T : Real)) :=
    Real.one_le_rpow hT.le (by positivity)
  have hquarter : 1 / (4 * T ^ (1 / (taoLittlewoodR T : Real))) ≤ (1 : Real) / 4 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact hdecay.trans_lt (hquarter.trans_lt (by norm_num))

/-- Fully instantiated finite Littlewood bound: `R` and `J` are now the
canonical ceiling/floor choices, rather than caller-supplied witnesses. -/
theorem riemannZeta_norm_le_littlewood_canonical (t σ : Real)
    (hT : 1 < taoLogFrequency t)
    (hL : 1 < Real.log (taoLogFrequency t))
    (hlarge :
      Real.log (Real.log (taoLogFrequency t)) ^ 2 /
          (8 * Real.log 2 * Real.log (taoLogFrequency t)) ≤
        1 / (4 * (Real.log (taoLogFrequency t)) ^ (1 / 8 : Real)))
    (hseparation :
      taoLittlewoodR (taoLogFrequency t) ≤ taoLittlewoodJ (taoLogFrequency t))
    (hσlower :
      1 - taoLittlewoodWidth (taoLogFrequency t)
          (taoLittlewoodR (taoLogFrequency t)) ≤ σ)
    (hσupper : σ ≤ 1) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (taoLittlewoodJ (taoLogFrequency t) : Real) *
        (Real.log (taoLogFrequency t) +
          (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
      (((2 ^ taoLittlewoodJ (taoLogFrequency t) : Nat) : Real)) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
      ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (((2 ^ taoLittlewoodJ (taoLogFrequency t) : Nat) : Real)) ^ (-σ) *
          (1 + 1 / σ) := by
  have hR := taoLittlewoodR_one hT hL
  exact riemannZeta_norm_le_littlewood_strip t σ
    (taoLittlewoodR (taoLogFrequency t)) (taoLittlewoodJ (taoLogFrequency t))
    hT hL hR hseparation (taoLittlewoodJ_top hT)
    (taoLittlewoodR_lower _) hlarge
    (taoLittlewoodWidth_lt_one_of_large hT hL hlarge) hσlower hσupper

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodThreshold -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


def TaoLittlewoodFrequencyConditions (T : Real) : Prop :=
  1 < T ∧
  1 < Real.log T ∧
  (Real.log (Real.log T) ^ 2 /
      (8 * Real.log 2 * Real.log T) ≤
    1 / (4 * (Real.log T) ^ (1 / 8 : Real))) ∧
  taoLittlewoodR T ≤ taoLittlewoodJ T

theorem eventually_taoLittlewoodFrequencyConditions :
    ∀ᶠ T : Real in atTop, TaoLittlewoodFrequencyConditions T := by
  have hlog : ∀ᶠ T : Real in atTop, 1 < Real.log T :=
    (Real.tendsto_log_atTop.eventually_gt_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hlog,
    eventually_taoLittlewood_large_scalar,
    eventually_taoLittlewood_scale_separation] with T hT hL hlarge hsep
  exact ⟨hT, hL, hlarge, hsep⟩

theorem exists_taoLittlewood_frequency_threshold :
    ∃ T₀ : Real, ∀ T, T₀ ≤ T → TaoLittlewoodFrequencyConditions T := by
  exact Filter.eventually_atTop.1 eventually_taoLittlewoodFrequencyConditions

/-- Eventual Littlewood bound with no scale witnesses or analytic premises.
The only caller input is that the literal frequency has crossed one fixed
absolute threshold. -/
theorem exists_riemannZeta_norm_le_littlewood_canonical :
    ∃ T₀ : Real, ∀ (t σ : Real), T₀ ≤ taoLogFrequency t →
      1 - taoLittlewoodWidth (taoLogFrequency t)
          (taoLittlewoodR (taoLogFrequency t)) ≤ σ →
      σ ≤ 1 →
      ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
        (taoLittlewoodJ (taoLogFrequency t) : Real) *
          (Real.log (taoLogFrequency t) +
            (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
        (((2 ^ taoLittlewoodJ (taoLogFrequency t) : Nat) : Real)) ^ (1 - σ) /
          ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
        ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
          (((2 ^ taoLittlewoodJ (taoLogFrequency t) : Nat) : Real)) ^ (-σ) *
            (1 + 1 / σ) := by
  obtain ⟨T₀, hT₀⟩ := exists_taoLittlewood_frequency_threshold
  refine ⟨T₀, fun t σ ht hσ0 hσ1 => ?_⟩
  obtain ⟨hT, hL, hlarge, hsep⟩ := hT₀ _ ht
  exact riemannZeta_norm_le_littlewood_canonical t σ hT hL hlarge hsep hσ0 hσ1

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoSecondDerivativeDyadicTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoLogDirichlet_short_secondDerivative_bound (t : Real) (N M : Nat)
    (hN : 0 < N) (hMN : M ≤ N) (ht : t ≠ 0) :
    ‖∑ n ∈ taoCorputInterval (N : Int) M,
        (n : Complex) ^ (-(t : Complex) * Complex.I)‖ / (N : Real) ≤
      (2 : Real) ^ 20 * taoSecondDerivativeRate N (taoLogFrequency t) := by
  have hraw := taoLogDirichlet_short_vdc_bound t 2 N M (by norm_num) hN hMN ht
  rw [taoVdcRate_two (N := (N : Real)) (T := taoLogFrequency t)
    (by positivity) (taoLogFrequency_pos ht), taoVdc_amplitude_two] at hraw
  have hrate : 0 ≤ taoSecondDerivativeRate (N : Real) (taoLogFrequency t) :=
    taoSecondDerivative_rate_nonneg (by positivity) (taoLogFrequency_pos ht)
  have hcoef : 256 * taoLogDerivativeAmplitude 2 ^ 2 ≤ (2 : Real) ^ 20 := by
    norm_num [taoLogDerivativeAmplitude]
  exact hraw.trans (mul_le_mul_of_nonneg_right hcoef hrate)

theorem taoDyadicWeightedDirichlet_secondDerivative_bound
    (t σ : Real) (N M : Nat) (hN : 0 < N) (hMN : M ≤ N)
    (ht : t ≠ 0) (hσ : 0 ≤ σ) :
    ‖∑ m ∈ Finset.range M, (taoDyadicWeight N σ m : Complex) *
        (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))‖ ≤
      (N : Real) * ((2 : Real) ^ 20 *
        taoSecondDerivativeRate N (taoLogFrequency t)) := by
  let z : Nat → Complex := fun m =>
    (((N + m : Nat) : Complex) ^ (-(t : Complex) * Complex.I))
  let w : Nat → Real := taoDyadicWeight N σ
  let B : Real := (N : Real) * ((2 : Real) ^ 20 *
    taoSecondDerivativeRate N (taoLogFrequency t))
  have hNp : 0 < (N : Real) := by exact_mod_cast hN
  have hB : 0 ≤ B := by
    unfold B
    have hrate := taoSecondDerivative_rate_nonneg hNp (taoLogFrequency_pos ht)
    positivity
  have hprefix (m : Nat) (hm : m ≤ M) : ‖taoPrefixSum z m‖ ≤ B := by
    have hmN := hm.trans hMN
    have h := taoLogDirichlet_short_secondDerivative_bound t N m hN hmN ht
    have hsum : taoPrefixSum z m =
        ∑ n ∈ taoCorputInterval (N : Int) m,
          (n : Complex) ^ (-(t : Complex) * Complex.I) := by
      unfold taoPrefixSum z
      rw [taoCorputInterval_sum_eq_range]
      apply Finset.sum_congr rfl
      intro i _hi
      norm_cast
    rw [hsum]
    unfold B
    simpa only [mul_comm] using (div_le_iff₀ hNp).mp h
  have hweighted := taoWeightedPrefix_norm_bound z w M hB
    (fun n _hn => taoDyadicWeight_nonneg N σ n)
    (fun n _hn => taoDyadicWeight_antitone hN hσ n) hprefix
  rw [show w 0 = 1 by exact taoDyadicWeight_zero hN σ, mul_one] at hweighted
  exact hweighted

/-- Uniform k=2 tail block, valid on both sides of the frequency scale.
This is the high-scale consumer needed when the Euler cutoff is moved
from `T` to `T^2`. -/
theorem taoDyadicComplexPower_secondDerivative_bound
    (t σ : Real) (N M : Nat) (hN : 0 < N) (hMN : M ≤ N)
    (ht : t ≠ 0) (hσ : 0 ≤ σ) :
    ‖∑ m ∈ Finset.range M,
        (((N + m : Nat) : Complex) ^
          (-((σ : Complex) + (t : Complex) * Complex.I)))‖ ≤
      (N : Real) ^ (1 - σ) * ((2 : Real) ^ 20 *
        taoSecondDerivativeRate N (taoLogFrequency t)) := by
  have hNR : 0 < (N : Real) := by exact_mod_cast hN
  have hweighted := taoDyadicWeightedDirichlet_secondDerivative_bound
    t σ N M hN hMN ht hσ
  have hscale : 0 ≤ (N : Real) ^ (-σ) := Real.rpow_nonneg hNR.le _
  have hmul := mul_le_mul_of_nonneg_left hweighted hscale
  have hid := taoDyadicComplexPower_sum_identity N M hN σ t
  have hscaleN : (N : Real) ^ (-σ) * (N : Real) =
      (N : Real) ^ (1 - σ) := by
    calc
      _ = (N : Real) ^ (-σ) * (N : Real) ^ (1 : Real) := by rw [Real.rpow_one]
      _ = (N : Real) ^ (-σ + 1) := by rw [Real.rpow_add hNR]
      _ = _ := by congr 1 <;> ring
  rw [← hid, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hscale]
  calc
    _ ≤ (N : Real) ^ (-σ) * ((N : Real) *
        ((2 : Real) ^ 20 * taoSecondDerivativeRate N (taoLogFrequency t))) := hmul
    _ = _ := by rw [← mul_assoc, hscaleN]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoFiniteDyadicSecondTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem taoFiniteDyadic_interval_decomposition (f : Nat → Complex)
    (J K : Nat) (hJK : J ≤ K) :
    (∑ r ∈ Finset.Ico J K, taoDyadicBlock f r) =
      ∑ n ∈ Finset.Ico (2 ^ J) (2 ^ K), f n := by
  induction K with
  | zero =>
      have hJ : J = 0 := by omega
      subst J
      simp
  | succ K ih =>
      by_cases hJK' : J ≤ K
      · rw [Finset.sum_Ico_succ_top hJK', ih hJK', taoDyadicBlock_eq_Ico]
        rw [Finset.sum_Ico_consecutive]
        · exact pow_le_pow_right₀ (by norm_num) hJK'
        · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · have hJ : J = K + 1 := by omega
        subst J
        simp

theorem taoDyadic_secondDerivative_uniform_tail_block
    (t σ : Real) (J K r : Nat) (ht : t ≠ 0)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hJr : J ≤ r) (hrK : r < K) :
    ‖taoDyadicBlock (taoZetaTerm σ t) r‖ ≤
      (2 : Real) ^ 20 *
        (((((2 ^ K : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ J : Nat) : Real)) ^ (-σ)) := by
  have hNr : 0 < 2 ^ r := by positivity
  have hblock := taoDyadicComplexPower_secondDerivative_bound
    t σ (2 ^ r) (2 ^ r) hNr le_rfl ht hσ0
  rw [taoDyadicBlock_zeta_eq]
  have hbaseR : (0 : Real) < ((2 ^ r : Nat) : Real) := by positivity
  have hbaseJ : (0 : Real) < ((2 ^ J : Nat) : Real) := by positivity
  have hbaseK : (0 : Real) < ((2 ^ K : Nat) : Real) := by positivity
  have hrKpowNat : 2 ^ r ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
  have hJrpowNat : 2 ^ J ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hJr
  have hrKpow : (((2 ^ r : Nat) : Real)) ≤ ((2 ^ K : Nat) : Real) := by exact_mod_cast hrKpowNat
  have hJrpow : (((2 ^ J : Nat) : Real)) ≤ ((2 ^ r : Nat) : Real) := by exact_mod_cast hJrpowNat
  have hdelta : 0 ≤ 1 - σ := by linarith
  have hfirstPow : (((2 ^ r : Nat) : Real)) ^ (1 - σ) ≤
      (((2 ^ K : Nat) : Real)) ^ (1 - σ) :=
    Real.rpow_le_rpow hbaseR.le hrKpow hdelta
  have hsecondPow : (((2 ^ r : Nat) : Real)) ^ (-σ) ≤
      (((2 ^ J : Nat) : Real)) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hbaseJ hJrpow (by linarith)
  have hlog : 0 ≤ Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t) := by
    have hT := taoLogFrequency_pos ht
    have hlog0 := Real.log_nonneg (by linarith : 1 ≤ 2 + taoLogFrequency t)
    positivity
  have hsqrt : 0 ≤ Real.sqrt (taoLogFrequency t) := Real.sqrt_nonneg _
  apply hblock.trans
  unfold taoSecondDerivativeRate
  have hscale : (((2 ^ r : Nat) : Real)) ^ (1 - σ) /
      ((2 ^ r : Nat) : Real) = (((2 ^ r : Nat) : Real)) ^ (-σ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hbaseR]
    congr 1 <;> ring
  have hsecondEq : (((2 ^ r : Nat) : Real)) ^ (1 - σ) *
      (Real.sqrt (taoLogFrequency t) / ((2 ^ r : Nat) : Real)) =
        Real.sqrt (taoLogFrequency t) * (((2 ^ r : Nat) : Real)) ^ (-σ) := by
    rw [show (((2 ^ r : Nat) : Real)) ^ (1 - σ) *
        (Real.sqrt (taoLogFrequency t) / ((2 ^ r : Nat) : Real)) =
          Real.sqrt (taoLogFrequency t) *
            ((((2 ^ r : Nat) : Real)) ^ (1 - σ) / ((2 ^ r : Nat) : Real)) by ring,
      hscale]
  have hfirstTerm : (((2 ^ r : Nat) : Real)) ^ (1 - σ) *
      Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t) ≤
        (((2 ^ K : Nat) : Real)) ^ (1 - σ) *
          Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t) := by
    calc
      _ = (((2 ^ r : Nat) : Real)) ^ (1 - σ) *
          (Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) := by ring
      _ ≤ (((2 ^ K : Nat) : Real)) ^ (1 - σ) *
          (Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) :=
        mul_le_mul_of_nonneg_right hfirstPow hlog
      _ = _ := by ring
  calc
    _ = (2 : Real) ^ 20 *
        (((((2 ^ r : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ r : Nat) : Real)) ^ (-σ)) := by
      calc
        _ = (2 : Real) ^ 20 *
            (((((2 ^ r : Nat) : Real)) ^ (1 - σ) *
                Real.log (2 + taoLogFrequency t) /
                  Real.sqrt (taoLogFrequency t)) +
              (((2 ^ r : Nat) : Real)) ^ (1 - σ) *
                (Real.sqrt (taoLogFrequency t) / ((2 ^ r : Nat) : Real))) := by ring
        _ = _ := by rw [hsecondEq]
    _ ≤ (2 : Real) ^ 20 *
        (((((2 ^ K : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ J : Nat) : Real)) ^ (-σ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        hfirstTerm
        (mul_le_mul_of_nonneg_left hsecondPow hsqrt)

theorem taoFiniteDyadic_secondDerivative_tail
    (t σ : Real) (J K : Nat) (ht : t ≠ 0)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hJK : J ≤ K) :
    ‖∑ n ∈ Finset.Ico (2 ^ J) (2 ^ K), taoZetaTerm σ t n‖ ≤
      ((K - J : Nat) : Real) * ((2 : Real) ^ 20 *
        (((((2 ^ K : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ J : Nat) : Real)) ^ (-σ))) := by
  rw [← taoFiniteDyadic_interval_decomposition (taoZetaTerm σ t) J K hJK]
  calc
    _ ≤ ∑ r ∈ Finset.Ico J K, ‖taoDyadicBlock (taoZetaTerm σ t) r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.Ico J K, (2 : Real) ^ 20 *
        (((((2 ^ K : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ J : Nat) : Real)) ^ (-σ)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact taoDyadic_secondDerivative_uniform_tail_block t σ J K r ht hσ0 hσ1
        (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
    _ = _ := by simp [nsmul_eq_mul]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaExtendedCutoff -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- Canonical zeta with an Euler cutoff beyond the frequency scale.  The
prefix up to `2^J` uses the arbitrary-order Littlewood estimate; the
remaining blocks up to `2^K` use the uniform k=2 estimate. -/
theorem riemannZeta_norm_le_extended_dyadic_cutoff
    (t σ : Real) (R J K : Nat)
    (ht : t ≠ 0) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hR : 1 ≤ R) (hRJ : R ≤ J) (hJK : J ≤ K)
    (hT1 : 1 ≤ taoLogFrequency t)
    (hTop : (((2 ^ J : Nat) : Real)) ≤ taoLogFrequency t)
    (hWidthR : 1 - σ ≤
      taoExplicitDecayExponent (taoLogFrequency t) (((2 ^ R : Nat) : Real))) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (J : Real) * ((((2 ^ R : Nat) : Real)) ^ (1 - σ) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
      ((K - J : Nat) : Real) * ((2 : Real) ^ 20 *
        (((((2 ^ K : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ J : Nat) : Real)) ^ (-σ))) +
      (((2 ^ K : Nat) : Real)) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
      ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (((2 ^ K : Nat) : Real)) ^ (-σ) * (1 + 1 / σ) := by
  have hN : 1 ≤ (2 ^ K : Nat) :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero K (by norm_num))
  have hzeta := riemannZeta_norm_le_partial_add_correction_add_error
    σ t hσ0 ht (2 ^ K) hN
  have hlow := taoFiniteDyadic_zeta_endpoint_conditions t σ R J ht hσ0.le hσ1
    hR hRJ hT1 hTop hWidthR
  have htail := taoFiniteDyadic_secondDerivative_tail t σ J K ht hσ0.le hσ1 hJK
  have hsplit : (∑ n ∈ Finset.Ico 1 (2 ^ K), taoZetaTerm σ t n) =
      (∑ n ∈ Finset.Ico 1 (2 ^ J), taoZetaTerm σ t n) +
        ∑ n ∈ Finset.Ico (2 ^ J) (2 ^ K), taoZetaTerm σ t n := by
    rw [Finset.sum_Ico_consecutive]
    · exact one_le_pow₀ (by norm_num)
    · exact pow_le_pow_right₀ (by norm_num) hJK
  have hpartial : ‖∑ n ∈ Finset.Ico 1 (2 ^ K), taoZetaTerm σ t n‖ ≤
      (J : Real) * ((((2 ^ R : Nat) : Real)) ^ (1 - σ) +
        (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
      ((K - J : Nat) : Real) * ((2 : Real) ^ 20 *
        (((((2 ^ K : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ J : Nat) : Real)) ^ (-σ))) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hlow htail)
  exact hzeta.trans (add_le_add (add_le_add hpartial le_rfl) le_rfl)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodExtendedCanonical -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Canonical Littlewood scales with the Euler cutoff moved to
`2^(2J)`, so the k=2 dyadic tail and Euler remainder carry a negative
power of the frequency. -/
theorem riemannZeta_norm_le_littlewood_extended_canonical
    (t σ : Real)
    (hT : 1 < taoLogFrequency t)
    (hL : 1 < Real.log (taoLogFrequency t))
    (hlarge :
      Real.log (Real.log (taoLogFrequency t)) ^ 2 /
          (8 * Real.log 2 * Real.log (taoLogFrequency t)) ≤
        1 / (4 * (Real.log (taoLogFrequency t)) ^ (1 / 8 : Real)))
    (hseparation :
      taoLittlewoodR (taoLogFrequency t) ≤ taoLittlewoodJ (taoLogFrequency t))
    (hσlower :
      1 - taoLittlewoodWidth (taoLogFrequency t)
          (taoLittlewoodR (taoLogFrequency t)) ≤ σ)
    (hσupper : σ ≤ 1) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (taoLittlewoodJ (taoLogFrequency t) : Real) *
        (Real.log (taoLogFrequency t) +
          (2 : Real) ^ 42 * Real.log (2 + taoLogFrequency t)) +
      (taoLittlewoodJ (taoLogFrequency t) : Real) * ((2 : Real) ^ 20 *
        (((((2 ^ (2 * taoLittlewoodJ (taoLogFrequency t)) : Nat) : Real)) ^ (1 - σ) *
            Real.log (2 + taoLogFrequency t) / Real.sqrt (taoLogFrequency t)) +
          Real.sqrt (taoLogFrequency t) *
            (((2 ^ taoLittlewoodJ (taoLogFrequency t) : Nat) : Real)) ^ (-σ))) +
      (((2 ^ (2 * taoLittlewoodJ (taoLogFrequency t)) : Nat) : Real)) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
      ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (((2 ^ (2 * taoLittlewoodJ (taoLogFrequency t)) : Nat) : Real)) ^ (-σ) *
          (1 + 1 / σ) := by
  let T := taoLogFrequency t
  let R := taoLittlewoodR T
  let J := taoLittlewoodJ T
  have ht : t ≠ 0 := by
    intro ht0
    subst t
    norm_num [T, taoLogFrequency] at hT
  have hR : 1 ≤ R := taoLittlewoodR_one hT hL
  have hwidthPos : 0 < taoLittlewoodWidth T R := taoLittlewoodWidth_pos hL hR
  have hwidthOne : taoLittlewoodWidth T R < 1 :=
    taoLittlewoodWidth_lt_one_of_large hT hL hlarge
  have hσ0 : 0 < σ := by linarith
  have hstrip : 1 - σ ≤ taoLittlewoodWidth T R := by linarith
  have hwidthDecay : taoLittlewoodWidth T R ≤
      taoExplicitDecayExponent T (((2 ^ R : Nat) : Real)) :=
    taoLittlewoodWidth_le_explicitDecay hT hL hR (taoLittlewoodR_lower T) hlarge
  have hbase := riemannZeta_norm_le_extended_dyadic_cutoff t σ R J (2 * J)
    ht hσ0 hσupper hR hseparation (by omega) hT.le
    (taoLittlewoodJ_top hT) (hstrip.trans hwidthDecay)
  have hbaseR : (1 : Real) ≤ ((2 ^ R : Nat) : Real) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero R (by norm_num)))
  have hsmall : (((2 ^ R : Nat) : Real)) ^ (1 - σ) ≤ Real.log T := by
    calc
      _ ≤ (((2 ^ R : Nat) : Real)) ^ (taoLittlewoodWidth T R) :=
        Real.rpow_le_rpow_of_exponent_le hbaseR hstrip
      _ = Real.log T := taoLittlewood_scale_rpow hL hR
  have hJ0 : (0 : Real) ≤ J := by positivity
  have hlow : (J : Real) * ((((2 ^ R : Nat) : Real)) ^ (1 - σ) +
      (2 : Real) ^ 42 * Real.log (2 + T)) ≤
      (J : Real) * (Real.log T + (2 : Real) ^ 42 * Real.log (2 + T)) :=
    mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl) hJ0
  have hsub : 2 * J - J = J := by omega
  rw [hsub] at hbase
  dsimp only [T, R, J] at hbase hlow ⊢
  exact hbase.trans (add_le_add (add_le_add (add_le_add hlow le_rfl) le_rfl) le_rfl)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodScalarBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem taoLittlewoodJ_cast_le_two_log {T : Real} (hT : 1 ≤ T) :
    (taoLittlewoodJ T : Real) ≤ 2 * Real.log T := by
  have hx0 : 0 ≤ Real.log T / Real.log 2 := by
    exact div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hfloor : (taoLittlewoodJ T : Real) ≤ Real.log T / Real.log 2 := by
    unfold taoLittlewoodJ
    exact Nat.floor_le hx0
  have hhalf : (1 : Real) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : Real) < 2)
    norm_num at h
    exact h
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hratio : Real.log T / Real.log 2 ≤ 2 * Real.log T := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
    nlinarith [mul_le_mul_of_nonneg_left hhalf hlog0]
  exact hfloor.trans hratio

theorem taoLittlewood_log_two_add_le_two_log {T : Real} (hT : 2 ≤ T) :
    Real.log (2 + T) ≤ 2 * Real.log T := by
  have hsq : 2 + T ≤ T ^ 2 := by nlinarith
  calc
    Real.log (2 + T) ≤ Real.log (T ^ 2) :=
      Real.log_le_log (by linarith : 0 < 2 + T) hsq
    _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num

theorem taoLittlewoodWidth_le_log_power {T : Real} {R : Nat}
    (hL : 1 < Real.log T) (hR : 1 ≤ R)
    (hRlow : 8 * Real.log T / Real.log (Real.log T) ≤ (R : Real))
    (hlarge :
      Real.log (Real.log T) ^ 2 /
          (8 * Real.log 2 * Real.log T) ≤
        1 / (4 * (Real.log T) ^ (1 / 8 : Real))) :
    taoLittlewoodWidth T R ≤
      1 / (4 * (Real.log T) ^ (1 / 8 : Real)) := by
  let L : Real := Real.log T
  let l : Real := Real.log L
  let r : Real := R
  have hLp : 0 < L := by unfold L; linarith
  have hlp : 0 < l := by unfold l; exact Real.log_pos hL
  have hrp : 0 < r := by unfold r; exact_mod_cast hR
  have hlog2 : (0 : Real) < Real.log 2 := Real.log_pos (by norm_num)
  have hdenOrder : 8 * L * Real.log 2 / l ≤ r * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hRlow hlog2.le
    dsimp only [L, l, r] at h ⊢
    convert h using 1 <;> ring
  have hdenLow : 0 < 8 * L * Real.log 2 / l := by positivity
  have hwidthFirst : l / (r * Real.log 2) ≤ l / (8 * L * Real.log 2 / l) :=
    div_le_div_of_nonneg_left hlp.le hdenLow hdenOrder
  have hquotient : l / (8 * L * Real.log 2 / l) =
      l ^ 2 / (8 * Real.log 2 * L) := by field_simp
  unfold taoLittlewoodWidth
  dsimp only [L, l, r] at hwidthFirst hlarge ⊢
  rw [hquotient] at hwidthFirst
  exact hwidthFirst.trans hlarge

theorem eventually_taoLittlewoodWidth_le_eighth :
    ∀ᶠ T : Real in atTop,
      taoLittlewoodWidth T (taoLittlewoodR T) ≤ (1 : Real) / 8 := by
  have hroot : ∀ᶠ T : Real in atTop,
      2 ≤ (Real.log T) ^ (1 / 8 : Real) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1 / 8)).comp
      Real.tendsto_log_atTop
    exact ht.eventually_ge_atTop 2
  filter_upwards [eventually_taoLittlewoodFrequencyConditions, hroot] with T hcond hrootT
  have hupper := taoLittlewoodWidth_le_log_power hcond.2.1
    (taoLittlewoodR_one hcond.1 hcond.2.1) (taoLittlewoodR_lower T) hcond.2.2.1
  have hden : 0 < 4 * (Real.log T) ^ (1 / 8 : Real) := by positivity
  have hquarter : 1 / (4 * (Real.log T) ^ (1 / 8 : Real)) ≤ (1 : Real) / 8 := by
    apply (div_le_div_iff₀ hden (by norm_num : (0 : Real) < 8)).2
    nlinarith
  exact hupper.trans hquarter

theorem eventually_log_le_quarter_rpow :
    ∀ᶠ T : Real in atTop, Real.log T ≤ T ^ (1 / 4 : Real) := by
  have htend : Tendsto (fun T : Real => Real.log T / T ^ (1 / 4 : Real))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : Real) < 1 / 4)).tendsto_div_nhds_zero
  have hratio : ∀ᶠ T : Real in atTop,
      Real.log T / T ^ (1 / 4 : Real) ≤ 1 := by
    have h := (tendsto_order.1 htend).2 1 (by norm_num)
    exact h.mono fun T hT => hT.le
  filter_upwards [hratio, eventually_gt_atTop 0] with T hratioT hT
  exact (div_le_one (Real.rpow_pos_of_pos hT _)).mp hratioT

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodExtendedPowers -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoLittlewood_strip_sigma_lower {T : Real} {R : Nat} {σ : Real}
    (hwidth : taoLittlewoodWidth T R ≤ (1 : Real) / 8)
    (hstrip : 1 - taoLittlewoodWidth T R ≤ σ) :
    (7 : Real) / 8 ≤ σ := by linarith

theorem taoLittlewood_extended_cutoff_power {T σ : Real}
    (hT : 1 < T) (hσ1 : σ ≤ 1)
    (hdelta : 1 - σ ≤ (1 : Real) / 8) :
    (((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)) ^ (1 - σ) ≤
      T ^ (1 / 4 : Real) := by
  have hJtop := taoLittlewoodJ_top hT
  have hQnat : 2 ^ (2 * taoLittlewoodJ T) = (2 ^ taoLittlewoodJ T) ^ 2 := by
    rw [show 2 * taoLittlewoodJ T = taoLittlewoodJ T + taoLittlewoodJ T by omega,
      pow_add, pow_two]
  have hQ : (((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)) ≤ T ^ 2 := by
    rw [hQnat]
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hJtop 2
  have hdelta0 : 0 ≤ 1 - σ := by linarith
  have hfirst := Real.rpow_le_rpow (by positivity) hQ hdelta0
  have hsecond : (T ^ 2) ^ (1 - σ) ≤ (T ^ 2) ^ (1 / 8 : Real) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith : (1 : Real) ≤ T ^ 2) hdelta
  apply hfirst.trans
  apply hsecond.trans_eq
  rw [← Real.rpow_natCast T 2,
    ← Real.rpow_mul (zero_le_one.trans hT.le)]
  congr 1
  norm_num

theorem taoLittlewood_base_cutoff_power {T σ : Real}
    (hT : 1 < T) (hσ1 : σ ≤ 1)
    (hdelta : 1 - σ ≤ (1 : Real) / 8) :
    (((2 ^ taoLittlewoodJ T : Nat) : Real)) ^ (1 - σ) ≤
      T ^ (1 / 8 : Real) := by
  have hJtop := taoLittlewoodJ_top hT
  have hdelta0 : 0 ≤ 1 - σ := by linarith
  exact (Real.rpow_le_rpow (by positivity) hJtop hdelta0).trans
    (Real.rpow_le_rpow_of_exponent_le hT.le hdelta)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodTailAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoLittlewood_quarter_square {T : Real} (hT : 0 < T) :
    T ^ (1 / 4 : Real) * T ^ (1 / 4 : Real) = Real.sqrt T := by
  rw [← Real.rpow_add hT, Real.sqrt_eq_rpow]
  congr 1
  norm_num

theorem taoLittlewood_sqrt_mul_eighth {T : Real} (hT : 0 < T) :
    Real.sqrt T * T ^ (1 / 8 : Real) = T ^ (5 / 8 : Real) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]
  congr 1
  norm_num

theorem taoLittlewood_high_tail_first_le_two {T σ : Real}
    (hT : 2 ≤ T) (hσ1 : σ ≤ 1) (hdelta : 1 - σ ≤ (1 : Real) / 8)
    (hlogQuarter : Real.log T ≤ T ^ (1 / 4 : Real)) :
    (((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)) ^ (1 - σ) *
        Real.log (2 + T) / Real.sqrt T ≤ 2 := by
  have hQ := taoLittlewood_extended_cutoff_power (by linarith : 1 < T) hσ1 hdelta
  have hlog := taoLittlewood_log_two_add_le_two_log hT
  have hlog2q : Real.log (2 + T) ≤ 2 * T ^ (1 / 4 : Real) :=
    hlog.trans (mul_le_mul_of_nonneg_left hlogQuarter (by norm_num))
  have hnum := mul_le_mul hQ hlog2q (Real.log_nonneg (by linarith : 1 ≤ 2 + T))
    (Real.rpow_nonneg (by positivity : 0 ≤ T) _)
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  apply (div_le_iff₀ hsqrt).2
  calc
    _ ≤ T ^ (1 / 4 : Real) * (2 * T ^ (1 / 4 : Real)) := hnum
    _ = 2 * (T ^ (1 / 4 : Real) * T ^ (1 / 4 : Real)) := by ring
    _ = 2 * Real.sqrt T := by rw [taoLittlewood_quarter_square (by linarith)]

theorem taoLittlewood_high_tail_second_le_two {T σ : Real}
    (hT : 2 ≤ T) (hσ1 : σ ≤ 1) (hdelta : 1 - σ ≤ (1 : Real) / 8) :
    Real.sqrt T * (((2 ^ taoLittlewoodJ T : Nat) : Real)) ^ (-σ) ≤ 2 := by
  let N : Real := ((2 ^ taoLittlewoodJ T : Nat) : Real)
  have hNpos : 0 < N := by unfold N; positivity
  have hNdelta := taoLittlewood_base_cutoff_power (T := T) (σ := σ)
    (by linarith : 1 < T) hσ1 hdelta
  have hNlower : T / 2 < N := by simpa only [N] using taoLittlewoodJ_bottom (by linarith : 1 < T)
  have hrewrite : N ^ (-σ) = N ^ (1 - σ) / N := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
    congr 1 <;> ring
  rw [hrewrite]
  have hnum : Real.sqrt T * N ^ (1 - σ) ≤ Real.sqrt T * T ^ (1 / 8 : Real) :=
    mul_le_mul_of_nonneg_left hNdelta (Real.sqrt_nonneg _)
  have hpow : T ^ (5 / 8 : Real) ≤ T := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : Real) ≤ T)
        (by norm_num : (5 / 8 : Real) ≤ 1))
  have hnumT : Real.sqrt T * N ^ (1 - σ) ≤ T := by
    exact hnum.trans (by rw [taoLittlewood_sqrt_mul_eighth (by linarith)]; exact hpow)
  rw [show Real.sqrt T * (N ^ (1 - σ) / N) =
    (Real.sqrt T * N ^ (1 - σ)) / N by ring]
  apply (div_le_iff₀ hNpos).2
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodEulerAbsorption -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoLogFrequency_abs_identity (t : Real) :
    |t| = 2 * Real.pi * taoLogFrequency t := by
  unfold taoLogFrequency
  field_simp [Real.pi_ne_zero]

theorem taoLittlewood_zeta_denominator_lower (t σ : Real) :
    taoLogFrequency t ≤
      ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ := by
  let z : Complex := ((σ : Complex) + (t : Complex) * Complex.I) - 1
  have him : |t| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    have hz : z.im = t := by simp [z]
    rw [hz] at h
    exact h
  have hpi : (1 : Real) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hT := taoLogFrequency_nonneg t
  have hfreq : taoLogFrequency t ≤ |t| := by
    rw [taoLogFrequency_abs_identity t]
    nlinarith
  exact hfreq.trans him

theorem taoLittlewood_extended_cutoff_lower {T : Real} (hT : 1 < T) :
    T ^ 2 / 4 < (((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)) := by
  let N : Real := ((2 ^ taoLittlewoodJ T : Nat) : Real)
  have hN : T / 2 < N := by simpa only [N] using taoLittlewoodJ_bottom hT
  have hsq : (T / 2) ^ 2 < N ^ 2 :=
    pow_lt_pow_left₀ hN (by positivity : 0 ≤ T / 2) (by norm_num)
  have hcast : (((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)) = N ^ 2 := by
    unfold N
    rw [show 2 * taoLittlewoodJ T = taoLittlewoodJ T + taoLittlewoodJ T by omega,
      pow_add]
    push_cast
    ring
  rw [hcast]
  nlinarith

theorem taoLittlewood_euler_correction_le_one {t σ : Real}
    (hT : 2 ≤ taoLogFrequency t) (hσ1 : σ ≤ 1)
    (hdelta : 1 - σ ≤ (1 : Real) / 8) :
    (((2 ^ (2 * taoLittlewoodJ (taoLogFrequency t)) : Nat) : Real)) ^ (1 - σ) /
        ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ ≤ 1 := by
  let T := taoLogFrequency t
  have hQ := taoLittlewood_extended_cutoff_power (T := T) (σ := σ)
    (by linarith : 1 < T) hσ1 hdelta
  have hpow : T ^ (1 / 4 : Real) ≤ T := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : Real) ≤ T)
        (by norm_num : (1 / 4 : Real) ≤ 1))
  have hden := taoLittlewood_zeta_denominator_lower t σ
  have hnumden : (((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)) ^ (1 - σ) ≤
      ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ :=
    hQ.trans (hpow.trans hden)
  have hdenpos : 0 < ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ :=
    (by linarith : 0 < T).trans_le hden
  exact (div_le_one hdenpos).2 hnumden

theorem taoLittlewood_complex_parameter_norm_le {t σ : Real}
    (hT : 1 ≤ taoLogFrequency t) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖(σ : Complex) + (t : Complex) * Complex.I‖ ≤
      9 * taoLogFrequency t := by
  let T := taoLogFrequency t
  have habs : |t| = 2 * Real.pi * T := taoLogFrequency_abs_identity t
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hnorm := Complex.norm_le_abs_re_add_abs_im
    ((σ : Complex) + (t : Complex) * Complex.I)
  have hre : (((σ : Complex) + (t : Complex) * Complex.I).re) = σ := by simp
  have him : (((σ : Complex) + (t : Complex) * Complex.I).im) = t := by simp
  rw [hre, him, abs_of_nonneg hσ0, habs] at hnorm
  dsimp only [T] at hnorm ⊢
  nlinarith [mul_le_mul_of_nonneg_right hT (by norm_num : (0 : Real) ≤ 1)]

theorem taoLittlewood_sigma_reciprocal_factor_le_three {σ : Real}
    (hσ : (7 : Real) / 8 ≤ σ) : 1 + 1 / σ ≤ 3 := by
  have hσp : 0 < σ := by linarith
  have hinv : 1 / σ ≤ 8 / 7 := by
    apply (div_le_div_iff₀ hσp (by norm_num : (0 : Real) < 7)).2
    nlinarith
  linarith

theorem taoLittlewood_euler_remainder_le_128 {t σ : Real}
    (hT : 2 ≤ taoLogFrequency t) (hσ1 : σ ≤ 1)
    (hdelta : 1 - σ ≤ (1 : Real) / 8) (hσ : (7 : Real) / 8 ≤ σ) :
    ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
        (((2 ^ (2 * taoLittlewoodJ (taoLogFrequency t)) : Nat) : Real)) ^ (-σ) *
          (1 + 1 / σ) ≤ 128 := by
  let T := taoLogFrequency t
  let Q : Real := ((2 ^ (2 * taoLittlewoodJ T) : Nat) : Real)
  have hQp : 0 < Q := by unfold Q; positivity
  have hQdelta := taoLittlewood_extended_cutoff_power (T := T) (σ := σ)
    (by linarith : 1 < T) hσ1 hdelta
  have hQlower : T ^ 2 / 4 < Q := by
    simpa only [Q] using taoLittlewood_extended_cutoff_lower (by linarith : 1 < T)
  have hnorm := taoLittlewood_complex_parameter_norm_le (t := t) (σ := σ)
    (by linarith : 1 ≤ taoLogFrequency t) (by linarith) hσ1
  have hfactor := taoLittlewood_sigma_reciprocal_factor_le_three hσ
  have hrewrite : Q ^ (-σ) = Q ^ (1 - σ) / Q := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hQp]
    congr 1 <;> ring
  rw [hrewrite]
  have hTq : T ^ (1 / 4 : Real) ≤ T := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : Real) ≤ T)
        (by norm_num : (1 / 4 : Real) ≤ 1))
  have hnumer : ‖(σ : Complex) + (t : Complex) * Complex.I‖ * Q ^ (1 - σ) ≤
      9 * T * T := mul_le_mul hnorm (hQdelta.trans hTq) (by positivity) (by positivity)
  have hquot : (‖(σ : Complex) + (t : Complex) * Complex.I‖ * Q ^ (1 - σ)) / Q < 36 := by
    apply (div_lt_iff₀ hQp).2
    nlinarith
  calc
    ‖(σ : Complex) + (t : Complex) * Complex.I‖ * (Q ^ (1 - σ) / Q) *
          (1 + 1 / σ) =
        ((‖(σ : Complex) + (t : Complex) * Complex.I‖ * Q ^ (1 - σ)) / Q) *
          (1 + 1 / σ) := by ring
    _ ≤ 36 * 3 := mul_le_mul hquot.le hfactor (by positivity) (by norm_num)
    _ ≤ 128 := by norm_num

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodFinalBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Fully explicit Littlewood bound for the canonical Riemann zeta
function. Every analytic, dyadic, cutoff, and scalar input is a proved
producer; the displayed hypotheses are only the eventual frequency
conditions and membership in the literal strip. -/
theorem riemannZeta_norm_le_littlewood_log_sq
    (t σ : Real)
    (hcond : TaoLittlewoodFrequencyConditions (taoLogFrequency t))
    (hwidth8 : taoLittlewoodWidth (taoLogFrequency t)
      (taoLittlewoodR (taoLogFrequency t)) ≤ (1 : Real) / 8)
    (hlogQuarter : Real.log (taoLogFrequency t) ≤
      (taoLogFrequency t) ^ (1 / 4 : Real))
    (hT2 : 2 ≤ taoLogFrequency t)
    (hσlower : 1 - taoLittlewoodWidth (taoLogFrequency t)
      (taoLittlewoodR (taoLogFrequency t)) ≤ σ)
    (hσupper : σ ≤ 1) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (2 : Real) ^ 46 * (Real.log (taoLogFrequency t)) ^ 2 := by
  let T := taoLogFrequency t
  let J := taoLittlewoodJ T
  let R := taoLittlewoodR T
  let L := Real.log T
  have hT : 1 < T := hcond.1
  have hL : 1 < L := hcond.2.1
  have hdelta : 1 - σ ≤ (1 : Real) / 8 := by
    have : 1 - σ ≤ taoLittlewoodWidth T R := by
      dsimp only [T, R] at hσlower ⊢
      linarith
    exact this.trans (by simpa only [T, R] using hwidth8)
  have hσ : (7 : Real) / 8 ≤ σ :=
    taoLittlewood_strip_sigma_lower hwidth8 hσlower
  have hbase := riemannZeta_norm_le_littlewood_extended_canonical t σ
    hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 hσlower hσupper
  let A : Real := (((2 ^ (2 * J) : Nat) : Real)) ^ (1 - σ) *
    Real.log (2 + T) / Real.sqrt T
  let B : Real := Real.sqrt T * (((2 ^ J : Nat) : Real)) ^ (-σ)
  let C : Real := (((2 ^ (2 * J) : Nat) : Real)) ^ (1 - σ) /
    ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖
  let D : Real := ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
    (((2 ^ (2 * J) : Nat) : Real)) ^ (-σ) * (1 + 1 / σ)
  have hA : A ≤ 2 := by
    unfold A
    exact taoLittlewood_high_tail_first_le_two hT2 hσupper hdelta
      (by simpa only [T] using hlogQuarter)
  have hB : B ≤ 2 := by
    unfold B
    exact taoLittlewood_high_tail_second_le_two hT2 hσupper hdelta
  have hC : C ≤ 1 := by
    unfold C
    exact taoLittlewood_euler_correction_le_one hT2 hσupper hdelta
  have hD : D ≤ 128 := by
    unfold D
    exact taoLittlewood_euler_remainder_le_128 hT2 hσupper hdelta hσ
  have hJ : (J : Real) ≤ 2 * L := by
    dsimp only [J, L, T]
    exact taoLittlewoodJ_cast_le_two_log hT.le
  have hlog : Real.log (2 + T) ≤ 2 * L := by
    dsimp only [L]
    exact taoLittlewood_log_two_add_le_two_log hT2
  have hL0 : 0 ≤ L := by linarith
  have hJ0 : (0 : Real) ≤ J := by positivity
  have hlog0 : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hmain : (J : Real) * (L + (2 : Real) ^ 42 * Real.log (2 + T)) ≤
      (2 : Real) ^ 45 * L ^ 2 := by
    have hbracket : L + (2 : Real) ^ 42 * Real.log (2 + T) ≤
        (1 + (2 : Real) ^ 43) * L := by
      calc
        _ ≤ L + (2 : Real) ^ 42 * (2 * L) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog
            (pow_nonneg (by norm_num : (0 : Real) ≤ 2) 42))
        _ = _ := by ring
    calc
      _ ≤ (2 * L) * ((1 + (2 : Real) ^ 43) * L) :=
        mul_le_mul hJ hbracket
          (add_nonneg hL0 (mul_nonneg (by positivity) hlog0))
          (mul_nonneg (by norm_num) hL0)
      _ = (2 * (1 + (2 : Real) ^ 43)) * L ^ 2 := by ring
      _ ≤ (2 : Real) ^ 45 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)
  have htail : (J : Real) * ((2 : Real) ^ 20 * (A + B)) ≤
      (2 : Real) ^ 23 * L ^ 2 := by
    have hA0 : 0 ≤ A := by unfold A; positivity
    have hB0 : 0 ≤ B := by unfold B; positivity
    have hab : A + B ≤ 4 := by linarith
    have hLsq : L ≤ L ^ 2 := by nlinarith
    calc
      _ ≤ (2 * L) * ((2 : Real) ^ 20 * 4) :=
        mul_le_mul hJ (mul_le_mul_of_nonneg_left hab (by positivity))
          (mul_nonneg (by positivity) (add_nonneg hA0 hB0))
          (mul_nonneg (by norm_num) hL0)
      _ = (2 : Real) ^ 23 * L := by norm_num; ring
      _ ≤ (2 : Real) ^ 23 * L ^ 2 :=
        mul_le_mul_of_nonneg_left hLsq (by positivity)
  have hCL : C ≤ L ^ 2 := hC.trans (by nlinarith)
  have hDL : D ≤ 128 * L ^ 2 := hD.trans (by nlinarith [sq_nonneg L])
  have hbase' : ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      (J : Real) * (L + (2 : Real) ^ 42 * Real.log (2 + T)) +
        (J : Real) * ((2 : Real) ^ 20 * (A + B)) + C + D := by
    simpa only [T, J, R, L, A, B, C, D] using hbase
  apply hbase'.trans
  calc
    _ ≤ (2 : Real) ^ 45 * (Real.log (taoLogFrequency t)) ^ 2 +
        (2 : Real) ^ 23 * (Real.log (taoLogFrequency t)) ^ 2 +
        (Real.log (taoLogFrequency t)) ^ 2 +
        128 * (Real.log (taoLogFrequency t)) ^ 2 :=
      add_le_add (add_le_add (add_le_add hmain htail) hCL) hDL
    _ ≤ (2 : Real) ^ 46 * (Real.log (taoLogFrequency t)) ^ 2 := by
      have hsquare : 0 ≤ (Real.log (taoLogFrequency t)) ^ 2 := sq_nonneg _
      nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoLittlewoodFinalThreshold -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


def TaoLittlewoodFinalFrequencyConditions (T : Real) : Prop :=
  TaoLittlewoodFrequencyConditions T ∧
  taoLittlewoodWidth T (taoLittlewoodR T) ≤ (1 : Real) / 8 ∧
  Real.log T ≤ T ^ (1 / 4 : Real) ∧
  2 ≤ T

theorem eventually_taoLittlewoodFinalFrequencyConditions :
    ∀ᶠ T : Real in atTop, TaoLittlewoodFinalFrequencyConditions T := by
  filter_upwards [eventually_taoLittlewoodFrequencyConditions,
    eventually_taoLittlewoodWidth_le_eighth,
    eventually_log_le_quarter_rpow, eventually_ge_atTop 2] with T hcond hwidth hlog hT
  exact ⟨hcond, hwidth, hlog, hT⟩

theorem exists_taoLittlewood_final_frequency_threshold :
    ∃ T₀ : Real, ∀ T, T₀ ≤ T → TaoLittlewoodFinalFrequencyConditions T := by
  exact Filter.eventually_atTop.1 eventually_taoLittlewoodFinalFrequencyConditions

/-- Standard eventual Littlewood bound with one absolute threshold and
no remaining scale, cutoff, or analytic hypotheses. -/
theorem exists_riemannZeta_norm_le_littlewood_log_sq :
    ∃ T₀ : Real, ∀ (t σ : Real), T₀ ≤ taoLogFrequency t →
      1 - taoLittlewoodWidth (taoLogFrequency t)
          (taoLittlewoodR (taoLogFrequency t)) ≤ σ →
      σ ≤ 1 →
      ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
        (2 : Real) ^ 46 * (Real.log (taoLogFrequency t)) ^ 2 := by
  obtain ⟨T₀, hT₀⟩ := exists_taoLittlewood_final_frequency_threshold
  refine ⟨T₀, fun t σ ht hσ0 hσ1 => ?_⟩
  obtain ⟨hcond, hwidth, hlog, hT⟩ := hT₀ _ ht
  exact riemannZeta_norm_le_littlewood_log_sq t σ hcond hwidth hlog hT hσ0 hσ1

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaLogDerivativePositivity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped ArithmeticFunction


def taoZetaLogDerivative (s : Complex) : Complex :=
  -deriv riemannZeta s / riemannZeta s

/-- Exact right-half-plane identification used by the de la Vallée
Poussin positivity argument. -/
theorem taoZetaLogDerivative_eq_vonMangoldtLSeries {s : Complex}
    (hs : 1 < s.re) :
    taoZetaLogDerivative s = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) s := by
  unfold taoZetaLogDerivative
  exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

theorem taoZeta_three_four_one_identity (θ : Real) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) =
      2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- The literal nonnegative trigonometric polynomial used to combine
the logarithmic derivatives at `σ`, `σ+it`, and `σ+2it`. -/
theorem taoZeta_three_four_one_nonneg (θ : Real) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [taoZeta_three_four_one_identity]
  positivity

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaEulerTermPositivity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoPureImaginaryCpow_re (t : Real) {n : Nat} (hn : 0 < n) :
    ((n : Complex) ^ (-(t : Complex) * Complex.I)).re =
      Real.cos (t * Real.log n) := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  rw [show (n : Complex) ^ (-(t : Complex) * Complex.I) =
    taoCorputPhase (taoCorputLogPhase t n) from (taoCorputLogPhase_cpow t hnR).symm]
  unfold taoCorputPhase taoCorputLogPhase
  have hphase : 2 * Real.pi * (-(t / (2 * Real.pi)) * Real.log (n : Real)) =
      -(t * Real.log (n : Real)) := by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [hphase]
  rw [Complex.exp_re]
  have hre : (((-(t * Real.log (n : Real)) : Real) : Complex) * Complex.I).re = 0 := by
    change (-(t * Real.log (n : Real))) * 0 - 0 * 1 = 0
    ring
  have him : (((-(t * Real.log (n : Real)) : Real) : Complex) * Complex.I).im =
      -(t * Real.log (n : Real)) := by
    change (-(t * Real.log (n : Real))) * 1 + 0 * 0 = -(t * Real.log (n : Real))
    ring
  rw [hre, him, Real.exp_zero, one_mul, Real.cos_neg]

theorem taoZetaTerm_re (σ t : Real) {n : Nat} (hn : 0 < n) :
    (taoZetaTerm σ t n).re =
      (n : Real) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hterm := taoDyadicWeight_complex_term n n hn hn le_rfl σ t
  rw [Nat.sub_self, taoDyadicWeight_zero hn, Complex.ofReal_one, mul_one] at hterm
  unfold taoZetaTerm
  rw [← hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, taoPureImaginaryCpow_re t hn]

theorem taoVonMangoldtLSeriesTerm_re (σ t : Real) {n : Nat} (hn : 0 < n) :
    (LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
      ((σ : Complex) + (t : Complex) * Complex.I) n).re =
      ArithmeticFunction.vonMangoldt n * (n : Real) ^ (-σ) *
        Real.cos (t * Real.log n) := by
  rw [LSeries.term_of_ne_zero (Nat.ne_of_gt hn), div_eq_mul_inv,
    ← Complex.cpow_neg, show -((σ : Complex) + (t : Complex) * Complex.I) =
      -((σ : Complex) + (t : Complex) * Complex.I) by rfl]
  change (((ArithmeticFunction.vonMangoldt n : Real) : Complex) *
    taoZetaTerm σ t n).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    taoZetaTerm_re σ t hn]
  ring

/-- Termwise source positivity before summing the von Mangoldt L-series. -/
theorem taoVonMangoldtLSeriesTerm_three_four_one_nonneg
    (σ t : Real) (n : Nat) :
    0 ≤ (3 * LSeries.term
        (fun m => (ArithmeticFunction.vonMangoldt m : Complex)) (σ : Complex) n +
      4 * LSeries.term
        (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
          ((σ : Complex) + (t : Complex) * Complex.I) n +
      LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) n).re := by
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [Complex.add_re, Complex.mul_re]
    rw [show (LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
        (σ : Complex) n).re = ArithmeticFunction.vonMangoldt n * (n : Real) ^ (-σ) from by
          simpa using taoVonMangoldtLSeriesTerm_re σ 0 hn,
      taoVonMangoldtLSeriesTerm_re σ t hn,
      taoVonMangoldtLSeriesTerm_re σ (2 * t) hn]
    norm_num
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hpow : 0 ≤ (n : Real) ^ (-σ) := by positivity
    have htrig := taoZeta_three_four_one_nonneg (t * Real.log n)
    have htwo : (2 * t) * Real.log n = 2 * (t * Real.log n) := by ring
    rw [htwo]
    nlinarith [mul_nonneg (mul_nonneg hΛ hpow) htrig]

/-- Summed Euler-series positivity on `σ>1`, before replacing each
L-series by the canonical logarithmic derivative. -/
theorem taoVonMangoldtLSeries_three_four_one_nonneg
    (σ t : Real) (hσ : 1 < σ) :
    0 ≤ (3 * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) (σ : Complex) +
      4 * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
        ((σ : Complex) + (t : Complex) * Complex.I) +
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
        ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)).re := by
  let f0 : Nat → Complex := fun n => LSeries.term
    (fun m => (ArithmeticFunction.vonMangoldt m : Complex)) (σ : Complex) n
  let f1 : Nat → Complex := fun n => LSeries.term
    (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
      ((σ : Complex) + (t : Complex) * Complex.I) n
  let f2 : Nat → Complex := fun n => LSeries.term
    (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
      ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) n
  let g : Nat → Complex := fun n => 3 * f0 n + 4 * f1 n + f2 n
  have hs0 : Summable f0 := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (σ : Complex)) (by simpa using hσ)
  have hs1 : Summable f1 := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (σ : Complex) + (t : Complex) * Complex.I) (by simpa using hσ)
  have hs2 : Summable f2 := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) (by simpa using hσ)
  have hg : Summable g := (hs0.mul_left 3).add (hs1.mul_left 4) |>.add hs2
  have heq : (∑' n, g n) =
      3 * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) (σ : Complex) +
      4 * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
        ((σ : Complex) + (t : Complex) * Complex.I) +
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
        ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) := by
    unfold g f0 f1 f2 LSeries
    rw [((hs0.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2,
      (hs0.mul_left 3).tsum_add (hs1.mul_left 4), tsum_mul_left, tsum_mul_left]
  rw [← heq, Complex.re_tsum hg]
  exact tsum_nonneg fun n => taoVonMangoldtLSeriesTerm_three_four_one_nonneg σ t n

/-- Canonical logarithmic-derivative positivity, consuming the summed
von Mangoldt Euler-series theorem. -/
theorem taoZetaLogDerivative_three_four_one_nonneg
    (σ t : Real) (hσ : 1 < σ) :
    0 ≤ (3 * taoZetaLogDerivative (σ : Complex) +
      4 * taoZetaLogDerivative ((σ : Complex) + (t : Complex) * Complex.I) +
      taoZetaLogDerivative
        ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)).re := by
  rw [taoZetaLogDerivative_eq_vonMangoldtLSeries (by simpa using hσ),
    taoZetaLogDerivative_eq_vonMangoldtLSeries (by simpa using hσ),
    taoZetaLogDerivative_eq_vonMangoldtLSeries (by simpa using hσ)]
  exact taoVonMangoldtLSeries_three_four_one_nonneg σ t hσ

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaLocalZeros -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


def taoZetaZerosInClosedBall (c : Complex) (R : Real) : Finset Complex :=
  ((isCompact_closedBall c R).inter_riemannZetaZeros_finite).toFinset

theorem mem_taoZetaZerosInClosedBall {c z : Complex} {R : Real} :
    z ∈ taoZetaZerosInClosedBall c R ↔ dist z c ≤ R ∧ riemannZeta z = 0 := by
  rw [taoZetaZerosInClosedBall, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    mem_closedBall, mem_riemannZetaZeros]

theorem taoZetaZerosInClosedBall_subset {c : Complex} {R₁ R₂ : Real}
    (hR : R₁ ≤ R₂) :
    taoZetaZerosInClosedBall c R₁ ⊆ taoZetaZerosInClosedBall c R₂ := by
  intro z hz
  rw [mem_taoZetaZerosInClosedBall] at hz ⊢
  exact ⟨hz.1.trans hR, hz.2⟩

theorem taoZetaZerosInClosedBall_erase_center {c : Complex} {R : Real}
    (hc : riemannZeta c ≠ 0) :
    (taoZetaZerosInClosedBall c R).erase c = taoZetaZerosInClosedBall c R := by
  rw [Finset.erase_eq_self]
  intro hcmem
  exact hc (mem_taoZetaZerosInClosedBall.mp hcmem).2

/-- The nearby-zero reciprocal sum uses the actual canonical zeta zero
set, with no caller-supplied list or finite certificate. -/
def taoZetaNearbyReciprocalSum (s : Complex) (R : Real) : Complex :=
  ∑ ρ ∈ taoZetaZerosInClosedBall s R, 1 / (s - ρ)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaNearbyZeroPositivity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem complex_re_finset_sum {α : Type*} (S : Finset α) (f : α → Complex) :
    (∑ x ∈ S, f x).re = ∑ x ∈ S, (f x).re := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [ha, ih, Complex.add_re]

theorem taoZetaZero_re_lt_one {ρ : Complex} (hρ : riemannZeta ρ = 0) :
    ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h) hρ

theorem taoZetaZero_reciprocal_re_nonneg {s ρ : Complex}
    (hs : 1 < s.re) (hρ : riemannZeta ρ = 0) :
    0 ≤ (1 / (s - ρ)).re := by
  have hre : 0 < (s - ρ).re := by
    rw [Complex.sub_re]
    linarith [taoZetaZero_re_lt_one hρ]
  rw [Complex.div_re]
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul]
  simpa only [zero_div, add_zero] using
    div_nonneg hre.le (Complex.normSq_nonneg (s - ρ))

theorem taoZetaNearbyReciprocalSum_re_nonneg {s : Complex} {R : Real}
    (hs : 1 < s.re) :
    0 ≤ (taoZetaNearbyReciprocalSum s R).re := by
  unfold taoZetaNearbyReciprocalSum
  have hreSum : (∑ ρ ∈ taoZetaZerosInClosedBall s R, 1 / (s - ρ)).re =
      ∑ ρ ∈ taoZetaZerosInClosedBall s R, (1 / (s - ρ)).re := by
    exact complex_re_finset_sum _ _
  rw [hreSum]
  exact Finset.sum_nonneg fun ρ hρ =>
    taoZetaZero_reciprocal_re_nonneg hs (mem_taoZetaZerosInClosedBall.mp hρ).2

theorem taoZetaNearbyReciprocalSum_re_ge_term {s ρ : Complex} {R : Real}
    (hs : 1 < s.re) (hρmem : ρ ∈ taoZetaZerosInClosedBall s R) :
    (1 / (s - ρ)).re ≤ (taoZetaNearbyReciprocalSum s R).re := by
  unfold taoZetaNearbyReciprocalSum
  have hreSum : (∑ z ∈ taoZetaZerosInClosedBall s R, 1 / (s - z)).re =
      ∑ z ∈ taoZetaZerosInClosedBall s R, (1 / (s - z)).re := by
    exact complex_re_finset_sum _ _
  rw [hreSum]
  have hρzero := (mem_taoZetaZerosInClosedBall.mp hρmem).2
  have hnonneg : ∀ z ∈ (taoZetaZerosInClosedBall s R).erase ρ,
      0 ≤ (1 / (s - z)).re := by
    intro z hz
    exact taoZetaZero_reciprocal_re_nonneg hs
      (mem_taoZetaZerosInClosedBall.mp (Finset.mem_of_mem_erase hz)).2
  rw [← Finset.add_sum_erase _ _ hρmem]
  exact le_add_of_nonneg_right (Finset.sum_nonneg hnonneg)

theorem dist_same_imaginary_part (σ β t : Real) :
    dist ((β : Complex) + (t : Complex) * Complex.I)
      ((σ : Complex) + (t : Complex) * Complex.I) = |σ - β| := by
  rw [Complex.dist_eq, show (β : Complex) + (t : Complex) * Complex.I -
      ((σ : Complex) + (t : Complex) * Complex.I) = ((β - σ : Real) : Complex) by
    push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem same_imaginary_zetaZero_mem_closedBall {σ β t R : Real}
    (hρ : riemannZeta ((β : Complex) + (t : Complex) * Complex.I) = 0)
    (hdist : |σ - β| ≤ R) :
    (β : Complex) + (t : Complex) * Complex.I ∈
      taoZetaZerosInClosedBall ((σ : Complex) + (t : Complex) * Complex.I) R := by
  rw [mem_taoZetaZerosInClosedBall, dist_same_imaginary_part]
  exact ⟨hdist, hρ⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoAnalyticNonzeroLog -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


/-- A nonvanishing holomorphic function on a disk has a normalized
holomorphic logarithm. The construction uses a primitive of `g'/g` and
does not assume a branch of the principal logarithm. -/
theorem exists_normalizedAnalyticLogOn_ball
    {g : Complex → Complex} {c : Complex} {R : Real}
    (hR : 0 < R) (hg : DifferentiableOn Complex g (ball c R))
    (hgn : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ H : Complex → Complex,
      H c = 0 ∧
      (∀ z ∈ ball c R, HasDerivAt H (logDeriv g z) z) ∧
      (∀ z ∈ ball c R, Complex.exp (H z) = g z / g c) := by
  have hderiv : DifferentiableOn Complex (deriv g) (ball c R) :=
    hg.deriv isOpen_ball
  have hlog : DifferentiableOn Complex (logDeriv g) (ball c R) := by
    intro z hz
    unfold logDeriv
    exact (hderiv z hz).div (hg z hz) (hgn z hz)
  obtain ⟨H, hHc, hH⟩ := hlog.isExactOn_ball.with_val_at c 0
  have hHdiff : DifferentiableOn Complex H (ball c R) := by
    intro z hz
    exact (hH z hz).differentiableAt.differentiableWithinAt
  let eH : Complex → Complex := fun z => Complex.exp (H z)
  have heHdiff : DifferentiableOn Complex eH (ball c R) := by
    intro z hz
    exact Complex.differentiableAt_exp.comp z (hH z hz).differentiableAt |>.differentiableWithinAt
  have heHnz : ∀ z ∈ ball c R, eH z ≠ 0 := fun z _hz => Complex.exp_ne_zero _
  have hlogEq : Set.EqOn (logDeriv eH) (logDeriv g) (ball c R) := by
    intro z hz
    change logDeriv (Complex.exp ∘ H) z = logDeriv g z
    rw [logDeriv_comp Complex.differentiableAt_exp (hH z hz).differentiableAt,
      Complex.logDeriv_exp, Pi.one_apply, one_mul, (hH z hz).deriv]
  obtain ⟨a, ha0, ha⟩ :=
    (logDeriv_eqOn_iff heHdiff hg isOpen_ball (convex_ball c R).isPreconnected
      hgn heHnz).mp hlogEq
  have hc : c ∈ ball c R := mem_ball_self hR
  have hac : a * g c = 1 := by
    have := ha hc
    simp only [eH, hHc, Complex.exp_zero, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hgc : g c ≠ 0 := hgn c hc
  have haeq : a = (g c)⁻¹ := by
    calc
      a = a * 1 := by ring
      _ = a * (g c * (g c)⁻¹) := by rw [mul_inv_cancel₀ hgc]
      _ = (a * g c) * (g c)⁻¹ := by ring
      _ = (g c)⁻¹ := by rw [hac, one_mul]
  refine ⟨H, hHc, hH, fun z hz => ?_⟩
  calc
    Complex.exp (H z) = a * g z := by
      simpa only [eH, Pi.smul_apply, smul_eq_mul] using ha hz
    _ = g z / g c := by rw [haeq, div_eq_mul_inv]; ring

theorem exists_normalizedAnalyticLogOn_ball_with_re
    {g : Complex → Complex} {c : Complex} {R : Real}
    (hR : 0 < R) (hg : DifferentiableOn Complex g (ball c R))
    (hgn : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ H : Complex → Complex,
      H c = 0 ∧
      (∀ z ∈ ball c R, HasDerivAt H (logDeriv g z) z) ∧
      (∀ z ∈ ball c R,
        (H z).re = Real.log ‖g z‖ - Real.log ‖g c‖) := by
  obtain ⟨H, hHc, hH, hExp⟩ := exists_normalizedAnalyticLogOn_ball hR hg hgn
  refine ⟨H, hHc, hH, fun z hz => ?_⟩
  have hgc : 0 < ‖g c‖ := norm_pos_iff.mpr (hgn c (mem_ball_self hR))
  have hgz : 0 < ‖g z‖ := norm_pos_iff.mpr (hgn z hz)
  have hnorm := congrArg norm (hExp z hz)
  rw [Complex.norm_exp, norm_div] at hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_exp, Real.log_div hgz.ne' hgc.ne'] at hlog
  exact hlog

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoBorelDerivativeBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


/-- Borel--Carathéodory followed by Schwarz gives the derivative bound
at the center. This is the quantitative engine for the residual
logarithmic derivative. -/
theorem norm_deriv_le_four_mul_div_of_re_le
    {H : Complex → Complex} {c : Complex} {R M : Real}
    (hR : 0 < R) (hM : 0 < M)
    (hH : DifferentiableOn Complex H (ball c R))
    (hHc : H c = 0)
    (hRe : ∀ z ∈ ball c R, (H z).re ≤ M) :
    ‖deriv H c‖ ≤ 4 * M / R := by
  let F : Complex → Complex := fun w => H (c + w)
  have hmem {w : Complex} (hw : w ∈ ball 0 R) : c + w ∈ ball c R := by
    rw [mem_ball, Complex.dist_eq]
    simpa using (mem_ball_zero_iff.mp hw)
  have hF : DifferentiableOn Complex F (ball 0 R) := by
    intro w hw
    have houter := (hH (c + w) (hmem hw)).differentiableAt
      (isOpen_ball.mem_nhds (hmem hw))
    exact (houter.comp w (by fun_prop : DifferentiableAt Complex (fun x => c + x) w)).differentiableWithinAt
  have hFmaps : MapsTo F (ball 0 R) {z | z.re ≤ M} := by
    intro w hw
    exact hRe (c + w) (hmem hw)
  have hF0 : F 0 = 0 := by simp [F, hHc]
  have hhalf : 0 < R / 2 := by positivity
  have hinner : DifferentiableOn Complex F (ball 0 (R / 2)) :=
    hF.mono (ball_subset_ball (by linarith))
  have hMapsInner : MapsTo F (ball 0 (R / 2)) (closedBall (F 0) (2 * M)) := by
    intro w hw
    have hwR : w ∈ ball 0 R := (ball_subset_ball (by linarith)) hw
    have hb := Complex.borelCaratheodory_zero hM hF hFmaps hR hwR hF0
    have hwnorm : ‖w‖ < R / 2 := mem_ball_zero_iff.mp hw
    have hden : 0 < R - ‖w‖ := by linarith
    have hbound : 2 * M * ‖w‖ / (R - ‖w‖) ≤ 2 * M := by
      apply (div_le_iff₀ hden).2
      nlinarith
    rw [mem_closedBall, hF0, dist_zero_right]
    exact hb.trans hbound
  have hs := Complex.norm_deriv_le_div_of_mapsTo_ball hinner hMapsInner hhalf
  have hHderiv : HasDerivAt F (deriv H c) 0 := by
    have hc : c ∈ ball c R := mem_ball_self hR
    have hHat := (hH c hc).differentiableAt (isOpen_ball.mem_nhds hc)
    have houter : HasDerivAt H (deriv H c) (c + 0) := by
      simpa only [add_zero] using hHat.hasDerivAt
    have hshift : HasDerivAt (fun x : Complex => c + x) 1 0 := by
      simpa only [add_comm] using! (hasDerivAt_id 0).const_add c
    have hcomp := houter.comp 0 hshift
    simpa only [F, mul_one] using! hcomp
  rw [hHderiv.deriv] at hs
  exact hs.trans_eq (by field_simp; ring)

/-- Quantitative logarithmic-derivative bound for a nonvanishing
holomorphic function on a disk, stated directly in terms of log-norm
growth from the center. -/
theorem norm_logDeriv_le_four_mul_div_of_log_norm_sub_le
    {g : Complex → Complex} {c : Complex} {R M : Real}
    (hR : 0 < R) (hM : 0 < M)
    (hg : DifferentiableOn Complex g (ball c R))
    (hgn : ∀ z ∈ ball c R, g z ≠ 0)
    (hlogNorm : ∀ z ∈ ball c R,
      Real.log ‖g z‖ - Real.log ‖g c‖ ≤ M) :
    ‖logDeriv g c‖ ≤ 4 * M / R := by
  obtain ⟨H, hHc, hH, hHre⟩ :=
    exists_normalizedAnalyticLogOn_ball_with_re hR hg hgn
  have hHdiff : DifferentiableOn Complex H (ball c R) := by
    intro z hz
    exact (hH z hz).differentiableAt.differentiableWithinAt
  have hbound := norm_deriv_le_four_mul_div_of_re_le hR hM hHdiff hHc
    (fun z hz => (hHre z hz).le.trans (hlogNorm z hz))
  rw [(hH c (mem_ball_self hR)).deriv] at hbound
  exact hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaDivisorFactor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem taoRiemannZeta_analyticOrderAt_ne_top {z : Complex} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hconn : IsPreconnected ({1}ᶜ : Set Complex) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : Complex)).isPreconnected
  have htwoMem : (2 : Complex) ∈ ({1}ᶜ : Set Complex) := by norm_num
  have htwoOrder : analyticOrderAt riemannZeta (2 : Complex) ≠ ⊤ := by
    have hzero : analyticOrderAt riemannZeta (2 : Complex) = 0 :=
      (analyticOn_riemannZeta (2 : Complex) htwoMem).analyticOrderAt_eq_zero.mpr
        (riemannZeta_ne_zero_of_one_le_re (s := (2 : Complex)) (by norm_num))
    rw [hzero]
    exact ENat.zero_ne_top
  exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hconn
    htwoMem (by simpa) htwoOrder

theorem taoRiemannZeta_meromorphicOrderAt_ne_top {z : Complex} (hz : z ≠ 1) :
    meromorphicOrderAt riemannZeta z ≠ ⊤ := by
  rw [(analyticOn_riemannZeta z (by simpa)).meromorphicOrderAt_eq]
  have horder := taoRiemannZeta_analyticOrderAt_ne_top hz
  rw [← ENat.coe_toNat horder]
  simp

def taoZetaLocalDivisor (c : Complex) (R : Real) :
    Function.locallyFinsuppWithin (closedBall c R) Int :=
  MeromorphicOn.divisor riemannZeta (closedBall c R)

theorem taoZetaLocalDivisor_support_finite (c : Complex) (R : Real) :
    (taoZetaLocalDivisor c R).support.Finite := by
  exact (taoZetaLocalDivisor c R).finiteSupport (isCompact_closedBall c R)

theorem taoZetaLocalDivisor_nonneg {c : Complex} {R : Real}
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1) :
    0 ≤ taoZetaLocalDivisor c R := by
  have hzetaAn : AnalyticOnNhd Complex riemannZeta (closedBall c R) :=
    analyticOn_riemannZeta.mono hAvoid
  have hzetaNF := hzetaAn.meromorphicNFOn
  simpa only [taoZetaLocalDivisor] using
    hzetaNF.divisor_nonneg_iff_analyticOnNhd.mpr hzetaAn

def taoZetaLocalFactorProduct (c : Complex) (R : Real) : Complex → Complex :=
  ∏ᶠ u, (· - u) ^ (taoZetaLocalDivisor c R) u

/-- Actual multiplicity-preserving factor extraction for canonical zeta
on a compact disk avoiding the pole. -/
theorem exists_taoZetaLocalZeroFreeFactor {c : Complex} {R : Real}
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1) :
    ∃ g : Complex → Complex,
      AnalyticOnNhd Complex g (closedBall c R) ∧
      (∀ u : (closedBall c R : Set Complex), g u ≠ 0) ∧
      riemannZeta =ᶠ[Filter.codiscreteWithin (closedBall c R)]
        taoZetaLocalFactorProduct c R • g := by
  have hzeta : MeromorphicOn riemannZeta (closedBall c R) :=
    (analyticOn_riemannZeta.mono hAvoid).meromorphicOn
  have hextract := hzeta.extract_zeros_poles
    (fun u => taoRiemannZeta_meromorphicOrderAt_ne_top (hAvoid u u.property))
    (taoZetaLocalDivisor_support_finite c R)
  simpa only [taoZetaLocalFactorProduct, taoZetaLocalDivisor] using hextract

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaFactorAtCenter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Filter
open scoped Topology


theorem eventuallyEq_nhdsNE_of_codiscreteWithin
    {f g : Complex → Complex} {U : Set Complex} {c : Complex}
    (hEq : f =ᶠ[codiscreteWithin U] g) (hc : c ∈ U) (hU : U ∈ 𝓝 c) :
    f =ᶠ[𝓝[≠] c] g := by
  rw [EventuallyEq, Filter.Eventually] at hEq ⊢
  have hcod := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hEq c hc
  have hUnhds : U ∈ 𝓝[≠] c := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨U, hU, Set.inter_subset_left⟩
  filter_upwards [hcod, hUnhds] with z hzEq hzU
  rcases hzEq with hzEq | hzComp
  · exact hzEq
  · exact False.elim (hzComp hzU)

/-- The multiplicity-preserving factor extraction is upgraded at an
interior nonzero center from codiscrete equality to actual local
equality, and hence to a logarithmic-derivative identity. -/
theorem exists_taoZetaLocalZeroFreeFactor_at_center
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hcne : riemannZeta c ≠ 0) :
    ∃ g : Complex → Complex,
      AnalyticOnNhd Complex g (closedBall c R) ∧
      (∀ u : (closedBall c R : Set Complex), g u ≠ 0) ∧
      riemannZeta =ᶠ[𝓝 c]
        (fun z => taoZetaLocalFactorProduct c R z * g z) ∧
      taoZetaLogDerivative c =
        -(logDeriv (taoZetaLocalFactorProduct c R) c + logDeriv g c) := by
  obtain ⟨g, hg, hgn, hEq⟩ := exists_taoZetaLocalZeroFreeFactor hAvoid
  let D := taoZetaLocalDivisor c R
  let φ := taoZetaLocalFactorProduct c R
  have hcU : c ∈ closedBall c R := by simp [hR.le]
  have hDzero : D c = 0 := by
    unfold D taoZetaLocalDivisor
    rw [MeromorphicOn.divisor_apply (analyticOn_riemannZeta.mono hAvoid).meromorphicOn hcU,
      (analyticOn_riemannZeta c (hAvoid c hcU)).meromorphicOrderAt_eq,
      (analyticOn_riemannZeta c (hAvoid c hcU)).analyticOrderAt_eq_zero.mpr hcne]
    simp
  have hfinite : D.support.Finite := by
    simpa only [D] using taoZetaLocalDivisor_support_finite c R
  have hφNF : MeromorphicNFAt φ c := by
    unfold φ taoZetaLocalFactorProduct
    exact Function.FactorizedRational.meromorphicNFOn_univ D (by trivial)
  have hφorder : meromorphicOrderAt φ c = 0 := by
    unfold φ taoZetaLocalFactorProduct
    rw [Function.FactorizedRational.meromorphicOrderAt_eq D hfinite, hDzero]
    norm_num
  have hφan : AnalyticAt Complex φ c :=
    hφNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hφorder])
  have hφne : φ c ≠ 0 := hφNF.meromorphicOrderAt_eq_zero_iff.mp hφorder
  let p : Complex → Complex := fun z => φ z * g z
  have hpan : AnalyticAt Complex p c := hφan.mul (hg c hcU)
  have hcod : riemannZeta =ᶠ[codiscreteWithin (closedBall c R)] p := by
    simpa only [p, φ, Pi.smul_apply, smul_eq_mul] using! hEq
  have hU : closedBall c R ∈ 𝓝 c :=
    Filter.mem_of_superset (ball_mem_nhds c hR) ball_subset_closedBall
  have hpunct := eventuallyEq_nhdsNE_of_codiscreteWithin hcod hcU hU
  have hfreq : ∃ᶠ z in 𝓝[≠] c, riemannZeta z = p z := hpunct.frequently
  have hzetaAn : AnalyticAt Complex riemannZeta c := analyticOn_riemannZeta c (hAvoid c hcU)
  have hlocal : riemannZeta =ᶠ[𝓝 c] p :=
    (hzetaAn.frequently_eq_iff_eventually_eq hpan).mp hfreq
  have hlogEq : logDeriv riemannZeta c = logDeriv p c := by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [hlocal.deriv_eq, hlocal.self_of_nhds]
  have hgc : g c ≠ 0 := hgn ⟨c, hcU⟩
  have hprod : logDeriv p c = logDeriv φ c + logDeriv g c := by
    unfold p
    exact logDeriv_mul c hφne hgc hφan.differentiableAt (hg c hcU).differentiableAt
  refine ⟨g, hg, hgn, ?_, ?_⟩
  · simpa only [p, φ] using hlocal
  · unfold taoZetaLogDerivative
    have htao : -deriv riemannZeta c / riemannZeta c = -logDeriv riemannZeta c := by
      unfold logDeriv
      simp only [Pi.div_apply]
      ring
    rw [htao, hlogEq, hprod]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaFactorLogDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


def taoZetaDivisorReciprocalSum (c : Complex) (R : Real) : Complex :=
  ∑ ρ ∈ (taoZetaLocalDivisor_support_finite c R).toFinset,
    ((taoZetaLocalDivisor c R ρ : Int) : Complex) / (c - ρ)

theorem taoZetaLocalFactorProduct_eq_finset_prod (c : Complex) (R : Real) :
    taoZetaLocalFactorProduct c R =
      ∏ ρ ∈ (taoZetaLocalDivisor_support_finite c R).toFinset,
        (· - ρ) ^ (taoZetaLocalDivisor c R ρ) := by
  unfold taoZetaLocalFactorProduct
  apply finprod_eq_prod_of_mulSupport_subset
  intro ρ hρ
  have hDmem : ρ ∈ (taoZetaLocalDivisor c R).support := by
    show taoZetaLocalDivisor c R ρ ≠ 0
    intro hD
    apply hρ
    funext z
    change (z - ρ) ^ (taoZetaLocalDivisor c R ρ) = 1
    rw [hD]
    simp
  change ρ ∈ (taoZetaLocalDivisor_support_finite c R).toFinset
  rw [Set.Finite.mem_toFinset]
  exact hDmem

theorem taoZetaLocalDivisor_center_eq_zero {c : Complex} {R : Real}
    (hR : 0 ≤ R) (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hcne : riemannZeta c ≠ 0) :
    taoZetaLocalDivisor c R c = 0 := by
  have hcU : c ∈ closedBall c R := by simp [hR]
  unfold taoZetaLocalDivisor
  rw [MeromorphicOn.divisor_apply (analyticOn_riemannZeta.mono hAvoid).meromorphicOn hcU,
    (analyticOn_riemannZeta c (hAvoid c hcU)).meromorphicOrderAt_eq,
    (analyticOn_riemannZeta c (hAvoid c hcU)).analyticOrderAt_eq_zero.mpr hcne]
  simp

/-- Exact multiplicity-weighted logarithmic derivative of the local
zeta factor product at a nonzero center. -/
theorem logDeriv_taoZetaLocalFactorProduct_eq_divisorSum
    {c : Complex} {R : Real} (hR : 0 ≤ R)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hcne : riemannZeta c ≠ 0) :
    logDeriv (taoZetaLocalFactorProduct c R) c =
      taoZetaDivisorReciprocalSum c R := by
  let D := taoZetaLocalDivisor c R
  have hfinite : D.support.Finite := by
    simpa only [D] using taoZetaLocalDivisor_support_finite c R
  let S := (taoZetaLocalDivisor_support_finite c R).toFinset
  have hDc : D c = 0 := by
    simpa only [D] using taoZetaLocalDivisor_center_eq_zero hR hAvoid hcne
  have hfactor_ne (ρ : Complex) (hρ : ρ ∈ S) :
      ((c - ρ) : Complex) ^ (D ρ) ≠ 0 := by
    by_cases hρc : ρ = c
    · subst ρ
      rw [hDc]
      simp
    · exact zpow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hρc))
  have hfactor_diff (ρ : Complex) (hρ : ρ ∈ S) :
      DifferentiableAt Complex (fun z : Complex => (z - ρ) ^ (D ρ)) c := by
    by_cases hρc : ρ = c
    · subst ρ
      rw [hDc]
      simp
    · exact (differentiableAt_zpow.2 (Or.inl (sub_ne_zero.mpr (Ne.symm hρc)))).comp c
        (differentiableAt_id.sub_const ρ)
  rw [taoZetaLocalFactorProduct_eq_finset_prod]
  have hfun : (∏ ρ ∈ S, ((fun z : Complex => z - ρ) ^ (D ρ))) =
      (fun z => ∏ ρ ∈ S, (z - ρ) ^ (D ρ)) := by
    funext z
    simp
  dsimp only [S, D] at hfun
  rw [hfun]
  change logDeriv (fun z => ∏ ρ ∈ S, (z - ρ) ^ (D ρ)) c =
    taoZetaDivisorReciprocalSum c R
  rw [show (fun z => ∏ ρ ∈ S, (z - ρ) ^ (D ρ)) = (∏ ρ ∈ S, fun z : ℂ => (z - ρ) ^ (D ρ)) by funext z; simp]
  rw [logDeriv_prod (s := S) (f := fun ρ z => (z - ρ) ^ (D ρ))
    (fun ρ hρ => hfactor_ne ρ hρ) (fun ρ hρ => hfactor_diff ρ hρ)]
  unfold taoZetaDivisorReciprocalSum
  change (∑ ρ ∈ S, logDeriv (fun z => (z - ρ) ^ (D ρ)) c) =
    ∑ ρ ∈ S, ((D ρ : Int) : Complex) / (c - ρ)
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [logDeriv_fun_zpow (by fun_prop : DifferentiableAt Complex (fun z : Complex => z - ρ) c)]
  unfold logDeriv
  simp only [Pi.div_apply]
  rw [deriv_sub_const]
  rw [show deriv (fun z : Complex => z) c = 1 by simpa using (deriv_id (x := c))]
  ring

/-- Exact nearby-zero expansion before the quantitative Borel bound on
the zero-free residual. -/
theorem exists_taoZetaNearbyExpansion_exact
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hcne : riemannZeta c ≠ 0) :
    ∃ g : Complex → Complex,
      AnalyticOnNhd Complex g (closedBall c R) ∧
      (∀ u : (closedBall c R : Set Complex), g u ≠ 0) ∧
      taoZetaLogDerivative c + taoZetaDivisorReciprocalSum c R =
        -logDeriv g c := by
  obtain ⟨g, hg, hgn, _hlocal, hdecomp⟩ :=
    exists_taoZetaLocalZeroFreeFactor_at_center hR hAvoid hcne
  refine ⟨g, hg, hgn, ?_⟩
  rw [hdecomp, logDeriv_taoZetaLocalFactorProduct_eq_divisorSum hR.le hAvoid hcne]
  ring

end

end Erdos1212Kernel
end
