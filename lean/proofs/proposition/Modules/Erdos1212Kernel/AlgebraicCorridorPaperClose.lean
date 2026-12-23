import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part068
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Erdos1212Kernel.AlgebraicCorridorPathSeparation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

def corridorSeparationIndex {a b : LatticePoint} (w : latticeGraph.Walk a b)
    (p : LatticePoint) : ℤ := corridorWalkFlux p w + (if p.y < b.y then 1 else 0)

theorem corridorSeparationIndex_step {a b p q : LatticePoint}
    (w : latticeGraph.Walk a b) (hadj : Adjacent p q)
    (hp : p ∉ w.support) (hq : q ∉ w.support)
    (hleft : a.x ≤ p.x) (hright : p.x < b.x) :
    corridorSeparationIndex w p = corridorSeparationIndex w q := by
  have h := corridorWalkFlux_move hadj w hp hq
  have hl : ¬p.x < a.x := by omega
  simp only [corridorVertexFlux, if_neg hl, if_pos hright, mul_zero, mul_one] at h
  unfold corridorSeparationIndex
  omega

theorem corridorSeparationIndex_along_walk {a b c d : LatticePoint}
    (w : latticeGraph.Walk a b) (v : latticeGraph.Walk c d)
    (hdisjoint : ∀ p ∈ v.support, p ∉ w.support)
    (hx : ∀ p ∈ v.support, a.x ≤ p.x ∧ p.x < b.x) :
    corridorSeparationIndex w c = corridorSeparationIndex w d := by
  induction v with
  | nil => rfl
  | @cons c e d h v ih =>
    have hstart := hx c (by simp)
    have hstep := corridorSeparationIndex_step w h
      (hdisjoint c (by simp))
      (hdisjoint e (by simp [v.start_mem_support])) hstart.1 hstart.2
    exact hstep.trans (ih (fun p hp => hdisjoint p (by simp [hp]))
      (fun p hp => hx p (by simp [hp])))

theorem corridorWalkFlux_zero_below {a b : LatticePoint} (w : latticeGraph.Walk a b)
    (p : LatticePoint) (hy : ∀ v ∈ w.support, p.y < v.y) : corridorWalkFlux p w = 0 := by
  induction w with
  | nil => rfl
  | @cons a c b h w ih =>
    have ha := hy a (by simp)
    have hc := hy c (by simp [w.start_mem_support])
    simp only [corridorWalkFlux, corridorEdgeFlux, if_pos ha, if_pos hc,
      sub_self, zero_mul, zero_add]
    exact ih (fun v hv => hy v (by simp [hv]))

theorem corridorWalkFlux_zero_above {a b : LatticePoint} (w : latticeGraph.Walk a b)
    (p : LatticePoint) (hy : ∀ v ∈ w.support, v.y ≤ p.y) : corridorWalkFlux p w = 0 := by
  induction w with
  | nil => rfl
  | @cons a c b h w ih =>
    have ha : ¬p.y < a.y := not_lt.mpr (hy a (by simp))
    have hc : ¬p.y < c.y := not_lt.mpr (hy c (by simp [w.start_mem_support]))
    simp only [corridorWalkFlux, corridorEdgeFlux, if_neg ha, if_neg hc,
      sub_self, zero_mul, zero_add]
    exact ih (fun v hv => hy v (by simp [hv]))

/-- The paper's separation argument with the endpoints extended outside the
rectangle: opposite indices force a shared lattice vertex. -/
theorem corridor_extended_paths_intersect {a b c d : LatticePoint}
    (w : latticeGraph.Walk a b) (v : latticeGraph.Walk c d)
    (hx : ∀ p ∈ v.support, a.x ≤ p.x ∧ p.x < b.x)
    (hbottom : ∀ p ∈ w.support, c.y < p.y)
    (htop : ∀ p ∈ w.support, p.y ≤ d.y) :
    ∃ p, p ∈ w.support ∧ p ∈ v.support := by
  by_contra hnot
  have hdisjoint : ∀ p ∈ v.support, p ∉ w.support := by
    intro p hp hw
    exact hnot ⟨p, hw, hp⟩
  have h := corridorSeparationIndex_along_walk w v hdisjoint hx
  have hc := hbottom b w.end_mem_support
  have hd : ¬d.y < b.y := not_lt.mpr (htop b w.end_mem_support)
  rw [corridorSeparationIndex, corridorSeparationIndex,
    corridorWalkFlux_zero_below w c hbottom,
    corridorWalkFlux_zero_above w d htop, if_pos hc, if_neg hd] at h
  norm_num at h

theorem CorridorRectangle.horizontal_vertical_walks_intersect
    (R : CorridorRectangle) (hb : 0 < R.bottom)
    {a b c d : LatticePoint} (w : latticeGraph.Walk a b) (v : latticeGraph.Walk c d)
    (ha : a.x = R.left) (hbe : b.x = R.right)
    (hc : c.y = R.bottom) (hd : d.y = R.top)
    (hw : ∀ p ∈ w.support, R.Contains p)
    (hv : ∀ p ∈ v.support, R.Contains p) :
    ∃ p, p ∈ w.support ∧ p ∈ v.support := by
  let b' : LatticePoint := ⟨b.x + 1, b.y⟩
  let c' : LatticePoint := ⟨c.x, c.y - 1⟩
  have hbb : Adjacent b b' := Or.inl ⟨rfl, rfl⟩
  have hcc : Adjacent c' c := by
    apply Or.inr ∘ Or.inr ∘ Or.inl
    exact ⟨by dsimp [c']; omega, rfl⟩
  change latticeGraph.Adj b b' at hbb
  change latticeGraph.Adj c' c at hcc
  let w' := w.concat hbb
  let v' := SimpleGraph.Walk.cons hcc v
  have hwMem : ∀ p ∈ w'.support, p ∈ w.support ∨ p = b' := by
    intro p hp
    simpa [w', SimpleGraph.Walk.support_concat] using! hp
  have hvMem : ∀ p ∈ v'.support, p = c' ∨ p ∈ v.support := by
    intro p hp
    simpa [v'] using! hp
  have hcx := hv c v.start_mem_support
  have hby := hw b w.end_mem_support
  have hx : ∀ p ∈ v'.support, a.x ≤ p.x ∧ p.x < b'.x := by
    intro p hp
    rcases hvMem p hp with rfl | hp
    · dsimp [c', b']
      rw [ha, hbe]
      exact ⟨hcx.1, by have h := hcx.2.1; omega⟩
    · have h := hv p hp
      dsimp [b']
      rw [ha, hbe]
      exact ⟨h.1, by have hh := h.2.1; omega⟩
  have hlo : ∀ p ∈ w'.support, c'.y < p.y := by
    intro p hp
    rcases hwMem p hp with hp | rfl
    · have h := (hw p hp).2.2.1
      dsimp [c']
      omega
    · dsimp [c', b']
      have h := hby.2.2.1
      omega
  have hhi : ∀ p ∈ w'.support, p.y ≤ d.y := by
    intro p hp
    rw [hd]
    rcases hwMem p hp with hp | rfl
    · exact (hw p hp).2.2.2
    · exact hby.2.2.2
  obtain ⟨p, hpw, hpv⟩ := corridor_extended_paths_intersect w' v' hx hlo hhi
  have hpne : p ≠ c' := by
    intro h
    have hh := hlo p hpw
    rw [h] at hh
    omega
  have hpvOrig : p ∈ v.support := (hvMem p hpv).resolve_left hpne
  have hpneB : p ≠ b' := by
    intro h
    have hh := (hv p hpvOrig).2.1
    rw [h] at hh
    dsimp [b'] at hh
    omega
  exact ⟨p, (hwMem p hpw).resolve_right hpneB, hpvOrig⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorSquareScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter

def squareHalfSide (N : ℝ) : ℕ := ⌊N * rho N / 100⌋₊
def squareStep (N : ℝ) : ℕ := squareHalfSide N / 10

theorem eventually_corridor_width_ge_exp :
    ∀ᶠ N : ℝ in atTop, Real.exp (19 * ell N / 20) ≤ N * rho N := by
  filter_upwards [eventually_large_domain] with N hdom
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hL : 0 < L N := zero_lt_one.trans_le hdom.2.2
  have hell : 0 ≤ ell N := zero_le_one.trans hdom.2.1
  have hsmall : ell N / (20000 * L N) ≤ ell N / 20 := by
    apply div_le_div_of_nonneg_left hell (by norm_num)
    linarith [hdom.2.2]
  change Real.exp (19 * ell N / 20) ≤ N * Real.exp (-ell N / (20000 * L N))
  conv_rhs => lhs; rw [← exp_ell hN]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith

theorem eventually_C_mul_nineTenths_lt_width (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C * N ^ (9 / 10 : ℝ) < N * rho N := by
  have ht : Tendsto (fun N : ℝ => Real.exp (ell N / 20)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa [div_eq_mul_inv, mul_comm] using
      ell_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 20)
  filter_upwards [eventually_large_domain, eventually_corridor_width_ge_exp,
    ht.eventually_gt_atTop C] with N hdom hwidth hC
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hpow : 0 < N ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hN _
  calc
    C * N ^ (9 / 10 : ℝ) < Real.exp (ell N / 20) * N ^ (9 / 10 : ℝ) :=
      mul_lt_mul_of_pos_right hC hpow
    _ = Real.exp (19 * ell N / 20) := by
      rw [Real.rpow_def_of_pos hN, ← Real.exp_add]
      congr 1
      unfold ell
      ring
    _ ≤ N * rho N := hwidth

theorem eventually_C_mul_nineTenths_lt_squareHalfSide (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C * N ^ (9 / 10 : ℝ) < (squareHalfSide N : ℝ) := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_nineTenths_lt_width (100 * (C + 1))]
    with N hdom hw
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hfloor := Nat.lt_floor_add_one (N * rho N / 100)
  change N * rho N / 100 < (squareHalfSide N : ℝ) + 1 at hfloor
  nlinarith

theorem squareHalfSide_div_nineTenths_tendsto :
    Tendsto (fun N : ℝ => (squareHalfSide N : ℝ) / N ^ (9 / 10 : ℝ))
      atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [eventually_large_domain,
    eventually_C_mul_nineTenths_lt_squareHalfSide C] with N hdom h
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hdom.1) _)).mpr
  exact h.le

theorem eventually_squareHalfSide_bounds :
    ∀ᶠ N : ℝ in atTop,
      10 ≤ squareHalfSide N ∧ (squareHalfSide N : ℝ) ≤ N / 100 ∧
      0 < squareStep N := by
  have hrho := rho_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_large_domain, hrho,
    eventually_C_mul_nineTenths_lt_squareHalfSide 10] with N hdom hrho hlarge
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hten : 10 ≤ squareHalfSide N := by
    have hreal : (10 : ℝ) ≤ squareHalfSide N := by nlinarith
    exact_mod_cast hreal
  have hrpos : 0 < rho N := Real.exp_pos _
  have hfloor : (squareHalfSide N : ℝ) ≤ N * rho N / 100 :=
    Nat.floor_le (by positivity)
  refine ⟨hten, ?_, Nat.div_pos hten (by norm_num)⟩
  have hmul := mul_le_mul_of_nonneg_left hrho.le hN.le
  nlinarith

theorem dyadic_squareHalfSide_div_nineTenths_tendsto :
    Tendsto (fun j : ℕ => (squareHalfSide (dyadicScale j) : ℝ) /
      (dyadicScale j) ^ (9 / 10 : ℝ)) atTop atTop :=
  squareHalfSide_div_nineTenths_tendsto.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorSquareGeometry -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section

def squareCenter (α : ℝ) (t : ℕ) : ℕ := ⌊α * t⌋₊

def corridorSquare (N α : ℝ) (t : ℕ) : CorridorRectangle where
  left := squareCenter α t - squareHalfSide N
  right := squareCenter α t + squareHalfSide N
  bottom := t - squareHalfSide N
  top := t + squareHalfSide N
  horizontal := by omega
  vertical := by omega

theorem square_center_error {α : ℝ} (hα : 0 ≤ α) (t : ℕ) :
    |(squareCenter α t : ℝ) - α * t| ≤ 1 := by
  have hfloor := Nat.floor_le (show 0 ≤ α * t by positivity)
  have hlt := Nat.lt_floor_add_one (α * t)
  change (squareCenter α t : ℝ) ≤ α * t at hfloor
  change α * t < (squareCenter α t : ℝ) + 1 at hlt
  rw [abs_le]
  constructor <;> linarith

theorem corridorSquare_coordinate_errors {N α : ℝ} {t : ℕ} {p : LatticePoint}
    (hp : (corridorSquare N α t).Contains p) :
    |(p.x : ℝ) - (squareCenter α t : ℝ)| ≤ squareHalfSide N ∧
      |(p.y : ℝ) - (t : ℝ)| ≤ squareHalfSide N := by
  have hxn : squareCenter α t ≤ p.x + squareHalfSide N := by
    have h := hp.1
    change squareCenter α t - squareHalfSide N ≤ p.x at h
    omega
  have hyn : t ≤ p.y + squareHalfSide N := by
    have h := hp.2.2.1
    change t - squareHalfSide N ≤ p.y at h
    omega
  have hxUpper : p.x ≤ squareCenter α t + squareHalfSide N := hp.2.1
  have hyUpper : p.y ≤ t + squareHalfSide N := hp.2.2.2
  have hxr : (squareCenter α t : ℝ) ≤ (p.x : ℝ) + squareHalfSide N := by exact_mod_cast hxn
  have hyr : (t : ℝ) ≤ (p.y : ℝ) + squareHalfSide N := by exact_mod_cast hyn
  have hxu : (p.x : ℝ) ≤ (squareCenter α t : ℝ) + squareHalfSide N := by exact_mod_cast hxUpper
  have hyu : (p.y : ℝ) ≤ (t : ℝ) + squareHalfSide N := by exact_mod_cast hyUpper
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem corridorSquare_linear_error {N α : ℝ} (hα : 0 ≤ α) {t : ℕ} {p : LatticePoint}
    (hp : (corridorSquare N α t).Contains p) :
    |(p.x : ℝ) - α * p.y| ≤ 1 + (1 + α) * (squareHalfSide N : ℝ) := by
  obtain ⟨hx, hy⟩ := corridorSquare_coordinate_errors hp
  have hc := square_center_error hα t
  have htri := abs_add_le ((p.x : ℝ) - squareCenter α t)
    ((squareCenter α t : ℝ) - α * t)
  have htri' := abs_add_le
    (((p.x : ℝ) - squareCenter α t) + ((squareCenter α t : ℝ) - α * t))
    (α * ((t : ℝ) - p.y))
  have hscaled : |α * ((t : ℝ) - p.y)| ≤ α * (squareHalfSide N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hα, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hy hα
  have heq : ((p.x : ℝ) - squareCenter α t) +
      ((squareCenter α t : ℝ) - α * t) + α * ((t : ℝ) - p.y) =
      (p.x : ℝ) - α * p.y := by ring
  rw [heq] at htri'
  nlinarith

theorem eventually_corridorSquare_contained :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ t : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ p : LatticePoint, (corridorSquare N α t).Contains p →
        directionCorridor N α p ∧
        |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N / 10 := by
  filter_upwards [eventually_large_domain, eventually_squareHalfSide_bounds]
    with N hdom hside
  intro α hα t ht htu p hp
  have hαlow : (4 / 3 : ℝ) < α := hα.1
  have hαup : α < (5 / 3 : ℝ) := hα.2
  have hαpos : 0 ≤ α := by linarith
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hr : 0 < rho N := Real.exp_pos _
  have hh10 : (10 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hside.1
  have hhN := hside.2.1
  have hhwidth : (squareHalfSide N : ℝ) ≤ N * rho N / 100 :=
    Nat.floor_le (by positivity)
  obtain ⟨hx, hy⟩ := corridorSquare_coordinate_errors hp
  have hc := square_center_error hαpos t
  rw [abs_le] at hx hy hc
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hcenterLow := mul_le_mul_of_nonneg_right hαlow.le ht0
  have hcenterUp := mul_le_mul_of_nonneg_right hαup.le ht0
  have hpxLow : N / 2 ≤ (p.x : ℝ) := by linarith
  have hpxUp : (p.x : ℝ) ≤ 4 * N := by linarith
  have hpyLow : N / 2 ≤ (p.y : ℝ) := by linarith
  have hpyUp : (p.y : ℝ) ≤ 4 * N := by linarith
  have hyPos : (0 : ℝ) < p.y := by linarith
  have hlinear := corridorSquare_linear_error hαpos hp
  have hlin3 : |(p.x : ℝ) - α * p.y| ≤ 3 * (squareHalfSide N : ℝ) := by
    nlinarith
  have hratio : |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N / 10 := by
    rw [show (p.x : ℝ) / (p.y : ℝ) - α =
      ((p.x : ℝ) - α * p.y) / p.y by field_simp,
      abs_div, abs_of_pos hyPos]
    apply (div_le_iff₀ hyPos).mpr
    have hyscale : N / 2 ≤ (p.y : ℝ) := hpyLow
    have hprod := mul_le_mul_of_nonneg_left hyscale hr.le
    nlinarith
  exact ⟨⟨hpxLow, hpxUp, hpyLow, hpyUp, hratio.trans (by linarith)⟩, hratio⟩

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorSquareOverlap -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section

theorem squareCenter_mono {α : ℝ} (hα : 0 ≤ α) {t u : ℕ} (htu : t ≤ u) :
    squareCenter α t ≤ squareCenter α u := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast htu) hα

theorem adjacent_squareCenter_displacement {N α : ℝ}
    (hα : α ∈ algebraicCorridorSlopeInterval) {t u : ℕ}
    (htu : t ≤ u) (hstep : u - t ≤ squareStep N) (hh : 12 ≤ squareHalfSide N) :
    ((squareCenter α u - squareCenter α t : ℕ) : ℝ) ≤
      (squareHalfSide N : ℝ) / 4 := by
  have hα0 : 0 ≤ α := by have h := hα.1; change 4 / 3 < α at h; linarith
  have hαup : α ≤ 5 / 3 := hα.2.le
  have hmono := squareCenter_mono hα0 htu
  have hfloorU : (squareCenter α u : ℝ) ≤ α * u :=
    Nat.floor_le (by positivity)
  have hfloorT : α * t < (squareCenter α t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsteps : 10 * squareStep N ≤ squareHalfSide N := by
    exact Nat.mul_div_le _ _
  have hdiff : (u : ℝ) - t ≤ (squareHalfSide N : ℝ) / 10 := by
    have hn : 10 * (u - t) ≤ squareHalfSide N :=
      (Nat.mul_le_mul_left 10 hstep).trans hsteps
    have hr : 10 * ((u : ℝ) - t) ≤ (squareHalfSide N : ℝ) := by
      exact_mod_cast hn
    linarith
  have htR : (t : ℝ) ≤ u := by exact_mod_cast htu
  have hhR : (12 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hh
  have hmul := mul_le_mul_of_nonneg_right hαup (sub_nonneg.mpr htR)
  rw [Nat.cast_sub hmono]
  nlinarith

theorem adjacent_square_horizontal_overlap {N α : ℝ}
    (hα : α ∈ algebraicCorridorSlopeInterval) {t u : ℕ}
    (htu : t ≤ u) (hstep : u - t ≤ squareStep N) (hh : 12 ≤ squareHalfSide N)
    (htCenter : squareHalfSide N ≤ squareCenter α t) :
    (corridorSquare N α u).left ≤ (corridorSquare N α t).right ∧
      7 * (squareHalfSide N : ℝ) / 4 ≤
        ((corridorSquare N α t).right : ℝ) - (corridorSquare N α u).left := by
  have hα0 : 0 ≤ α := by have h := hα.1; change 4 / 3 < α at h; linarith
  have hmono := squareCenter_mono hα0 htu
  have huCenter : squareHalfSide N ≤ squareCenter α u := htCenter.trans hmono
  have hdelta := adjacent_squareCenter_displacement hα htu hstep hh
  rw [Nat.cast_sub hmono] at hdelta
  have hgap : 7 * (squareHalfSide N : ℝ) / 4 ≤
      ((corridorSquare N α t).right : ℝ) - (corridorSquare N α u).left := by
    change 7 * (squareHalfSide N : ℝ) / 4 ≤
      ((squareCenter α t + squareHalfSide N : ℕ) : ℝ) -
        ((squareCenter α u - squareHalfSide N : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_sub huCenter]
    linarith
  refine ⟨?_, hgap⟩
  have hhNonneg : (0 : ℝ) ≤ squareHalfSide N := by positivity
  have hr : ((corridorSquare N α u).left : ℝ) ≤ (corridorSquare N α t).right := by
    linarith
  exact_mod_cast hr

def adjacentSquareBridge (N α : ℝ) (t u : ℕ)
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right) :
    CorridorRectangle where
  left := (corridorSquare N α u).left
  right := (corridorSquare N α t).right
  bottom := (corridorSquare N α t).bottom
  top := (corridorSquare N α u).top
  horizontal := hoverlap
  vertical := by dsimp [corridorSquare]; omega

theorem adjacentSquareBridge_vertical_span {N α : ℝ} {t u : ℕ}
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right)
    (hstep : u - t ≤ squareStep N) (ht : squareHalfSide N ≤ t) :
    ((adjacentSquareBridge N α t u htu hoverlap).top : ℝ) -
        (adjacentSquareBridge N α t u htu hoverlap).bottom ≤
      21 * (squareHalfSide N : ℝ) / 10 := by
  have hsteps : 10 * squareStep N ≤ squareHalfSide N := Nat.mul_div_le _ _
  have hn : 10 * (u - t) ≤ squareHalfSide N :=
    (Nat.mul_le_mul_left 10 hstep).trans hsteps
  have hr : 10 * ((u : ℝ) - t) ≤ (squareHalfSide N : ℝ) := by exact_mod_cast hn
  change ((u + squareHalfSide N : ℕ) : ℝ) -
    ((t - squareHalfSide N : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Nat.cast_sub ht]
  linarith

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorBridgeGeometry -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section

theorem adjacentSquareBridge_errors {N α : ℝ} (hα : 0 ≤ α) {t u : ℕ}
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right)
    (hstep : u - t ≤ squareStep N) {p : LatticePoint}
    (hp : (adjacentSquareBridge N α t u htu hoverlap).Contains p) :
    |(p.x : ℝ) - (squareCenter α t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 ∧
      |(p.y : ℝ) - (t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 := by
  have hm := squareCenter_mono hα htu
  have hxl : squareCenter α u - squareHalfSide N ≤ p.x := hp.1
  have hxu : p.x ≤ squareCenter α t + squareHalfSide N := hp.2.1
  have hyl : t - squareHalfSide N ≤ p.y := hp.2.2.1
  have hyu : p.y ≤ u + squareHalfSide N := hp.2.2.2
  have hsteps : 10 * (u - t) ≤ squareHalfSide N :=
    (Nat.mul_le_mul_left 10 hstep).trans (Nat.mul_div_le _ _)
  have hxn : squareCenter α t ≤ p.x + squareHalfSide N := by omega
  have hyn : t ≤ p.y + squareHalfSide N := by omega
  have hxr : (squareCenter α t : ℝ) ≤ (p.x : ℝ) + squareHalfSide N := by exact_mod_cast hxn
  have hyr : (t : ℝ) ≤ (p.y : ℝ) + squareHalfSide N := by exact_mod_cast hyn
  have hxur : (p.x : ℝ) ≤ (squareCenter α t : ℝ) + squareHalfSide N := by exact_mod_cast hxu
  have hyur : (p.y : ℝ) ≤ (u : ℝ) + squareHalfSide N := by exact_mod_cast hyu
  have hsr : 10 * ((u : ℝ) - t) ≤ (squareHalfSide N : ℝ) := by exact_mod_cast hsteps
  have hh : (0 : ℝ) ≤ squareHalfSide N := by positivity
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem eventually_expanded_square_errors_contained :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ t : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ p : LatticePoint,
        |(p.x : ℝ) - (squareCenter α t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 →
        |(p.y : ℝ) - (t : ℝ)| ≤ 5 * (squareHalfSide N : ℝ) / 4 →
        directionCorridor N α p := by
  filter_upwards [eventually_large_domain, eventually_squareHalfSide_bounds]
    with N hdom hside
  intro α hα t ht htu p hx hy
  have hαlow : (4 / 3 : ℝ) < α := hα.1
  have hαup : α < (5 / 3 : ℝ) := hα.2
  have hαpos : 0 ≤ α := by linarith
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hr : 0 < rho N := Real.exp_pos _
  have hh10 : (10 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hside.1
  have hhN := hside.2.1
  have hhwidth : (squareHalfSide N : ℝ) ≤ N * rho N / 100 := Nat.floor_le (by positivity)
  have hc := square_center_error hαpos t
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hl := mul_le_mul_of_nonneg_right hαlow.le ht0
  have hu := mul_le_mul_of_nonneg_right hαup.le ht0
  have hxb := abs_le.mp hx
  have hyb := abs_le.mp hy
  have hcb := abs_le.mp hc
  have hpxLow : N / 2 ≤ (p.x : ℝ) := by linarith
  have hpxUp : (p.x : ℝ) ≤ 4 * N := by linarith
  have hpyLow : N / 2 ≤ (p.y : ℝ) := by linarith
  have hpyUp : (p.y : ℝ) ≤ 4 * N := by linarith
  have hyPos : (0 : ℝ) < p.y := by linarith
  have hlinear : |(p.x : ℝ) - α * p.y| ≤ 4 * (squareHalfSide N : ℝ) := by
    have ha := abs_add_le ((p.x : ℝ) - squareCenter α t) ((squareCenter α t : ℝ) - α * t)
    have hb := abs_add_le (((p.x : ℝ) - squareCenter α t) + ((squareCenter α t : ℝ) - α * t))
      (α * ((t : ℝ) - p.y))
    have hs : |α * ((t : ℝ) - p.y)| ≤ α * (5 * (squareHalfSide N : ℝ) / 4) := by
      rw [abs_mul, abs_of_nonneg hαpos, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hy hαpos
    rw [show ((p.x : ℝ) - squareCenter α t) + ((squareCenter α t : ℝ) - α * t) +
      α * ((t : ℝ) - p.y) = (p.x : ℝ) - α * p.y by ring] at hb
    nlinarith
  refine ⟨hpxLow, hpxUp, hpyLow, hpyUp, ?_⟩
  rw [show (p.x : ℝ) / (p.y : ℝ) - α = ((p.x : ℝ) - α * p.y) / p.y by field_simp,
    abs_div, abs_of_pos hyPos]
  apply (div_le_iff₀ hyPos).mpr
  have hs := mul_le_mul_of_nonneg_left hpyLow hr.le
  nlinarith

theorem eventually_adjacentSquareBridge_contained :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ t u : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ htu : t ≤ u,
      ∀ hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right,
      u - t ≤ squareStep N →
      ∀ p, (adjacentSquareBridge N α t u htu hoverlap).Contains p → directionCorridor N α p := by
  filter_upwards [eventually_expanded_square_errors_contained] with N h
  intro α hα t u ht htuMax htu hoverlap hstep p hp
  have hα0 : 0 ≤ α := by have hh := hα.1; change 4 / 3 < α at hh; linarith
  obtain ⟨hx, hy⟩ := adjacentSquareBridge_errors hα0 htu hoverlap hstep hp
  exact h α hα t ht htuMax p hx hy

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorCrossingProduction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section
open CorridorScale

/-- Read the actual endpoint bounds from containment, rather than requiring
the global gluing consumer to supply them independently. -/
theorem CorridorRectangle.bounds_of_directionCorridor {N α : ℝ}
    (R : CorridorRectangle) (hN : 8 ≤ N)
    (h : ∀ p, R.Contains p → directionCorridor N α p) :
    2 < R.left ∧ 2 < R.bottom ∧
      Nat.floor (N / 2) ≤ R.left ∧ Nat.floor (N / 2) ≤ R.bottom ∧
      R.right ≤ Nat.floor (4 * N) ∧ R.top ≤ Nat.floor (4 * N) := by
  have hlo := h ⟨R.left, R.bottom⟩
    ⟨le_rfl, R.horizontal, le_rfl, R.vertical⟩
  have hhi := h ⟨R.right, R.top⟩
    ⟨R.horizontal, le_rfl, R.vertical, le_rfl⟩
  have hl : N / 2 ≤ (R.left : ℝ) := hlo.1
  have hb : N / 2 ≤ (R.bottom : ℝ) := hlo.2.2.1
  have hlf : Nat.floor (N / 2) ≤ R.left := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans hl
  have hbf : Nat.floor (N / 2) ≤ R.bottom := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans hb
  refine ⟨?_, ?_, hlf, hbf, Nat.le_floor hhi.2.1, Nat.le_floor hhi.2.2.2.1⟩
  · have hr : (2 : ℝ) < R.left := by linarith
    exact_mod_cast hr
  · have hr : (2 : ℝ) < R.bottom := by linarith
    exact_mod_cast hr

theorem CorridorScale.eventually_contained_rectangle_crossings :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (α : ℝ) (R : CorridorRectangle),
      DirectionAvoidance N α →
      (∀ p, R.Contains p → directionCorridor N α p) →
      (R.bottom < R.top →
        N ^ (9 / 10 : ℝ) ≤ ((R.top - R.bottom + 1 : ℕ) : ℝ) →
        R.SafeHorizontalCrossing) ∧
      (R.left < R.right →
        N ^ (9 / 10 : ℝ) ≤ ((R.right - R.left + 1 : ℕ) : ℝ) →
        R.SafeVerticalCrossing) := by
  filter_upwards [eventually_safe_horizontal_crossing, eventually_safe_vertical_crossing,
    Filter.eventually_ge_atTop (8 : ℝ)] with N hh hv hN
  intro α R havoid hcorr
  obtain ⟨hl, hb, hlf, hbf, hrf, htf⟩ := R.bounds_of_directionCorridor hN hcorr
  exact ⟨fun hlt hsize => hh α R havoid hl (by omega) hlt hbf htf hsize hcorr,
    fun hlt hsize => hv α R havoid hb (by omega) hlt hlf hrf hsize hcorr⟩

namespace CorridorScale

theorem eventually_corridorSquare_safe_horizontal :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance N α → ∀ t : ℕ, N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
        (corridorSquare N α t).SafeHorizontalCrossing := by
  filter_upwards [eventually_contained_rectangle_crossings,
    eventually_corridorSquare_contained, eventually_squareHalfSide_bounds,
    eventually_C_mul_nineTenths_lt_squareHalfSide 1] with N hcross hcont hside hsize
  intro α hα havoid t ht htu
  apply (hcross α (corridorSquare N α t) havoid
    (fun p hp => (hcont α hα t ht htu p hp).1)).1
  · dsimp [corridorSquare]
    have hh := hside.1
    omega
  · have hn : squareHalfSide N ≤
        (corridorSquare N α t).top - (corridorSquare N α t).bottom + 1 := by
      dsimp [corridorSquare]
      omega
    have hr : (squareHalfSide N : ℝ) ≤
        (( (corridorSquare N α t).top - (corridorSquare N α t).bottom + 1 : ℕ) : ℝ) :=
      by exact_mod_cast hn
    linarith

theorem eventually_adjacentSquareBridge_safe_vertical :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance N α → ∀ t u : ℕ,
      N ≤ (t : ℝ) → (t : ℝ) ≤ 2 * N →
      ∀ htu : t ≤ u,
      ∀ hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right,
      u - t ≤ squareStep N → squareHalfSide N ≤ squareCenter α t →
      (adjacentSquareBridge N α t u htu hoverlap).SafeVerticalCrossing := by
  filter_upwards [eventually_contained_rectangle_crossings,
    eventually_adjacentSquareBridge_contained, eventually_large_domain,
    eventually_C_mul_nineTenths_lt_squareHalfSide 12] with N hcross hcont hdom hsize
  intro α hα havoid t u ht htuN htu hoverlap hstep hcenter
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hhR : (12 : ℝ) ≤ squareHalfSide N := by nlinarith
  have hh : 12 ≤ squareHalfSide N := by exact_mod_cast hhR
  have hgap := (adjacent_square_horizontal_overlap hα htu hstep hh hcenter).2
  have hwidthR : ((corridorSquare N α u).left : ℝ) <
      (corridorSquare N α t).right := by linarith
  have hwidth : (corridorSquare N α u).left < (corridorSquare N α t).right :=
    by exact_mod_cast hwidthR
  apply (hcross α (adjacentSquareBridge N α t u htu hoverlap) havoid
    (hcont α hα t u ht htuN htu hoverlap hstep)).2 hwidth
  change N ^ (9 / 10 : ℝ) ≤
    (((corridorSquare N α t).right - (corridorSquare N α u).left + 1 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_sub hoverlap, Nat.cast_one]
  nlinarith

end CorridorScale
end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorCrossingRestriction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

private theorem corridor_nn_y_le_succ {p q : LatticePoint} (h : Adjacent p q) :
    q.y ≤ p.y + 1 := by
  rcases h with h | h | h | h <;> omega

theorem corridor_nn_walk_interval_band
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {i j lower B : ℕ} (hij : i ≤ j)
    (hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k)) :
    ∃ subwalk : latticeGraph.Walk (walk.getVert i) (walk.getVert j),
      (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
      subwalk.support ⊆ walk.support := by
  let subwalk := corridorWalkInterval walk i j hij
  refine ⟨subwalk, ?_, corridorWalkInterval_support_subset walk i j hij⟩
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

theorem exists_corridor_nn_band_subwalk
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {lower B : ℕ} (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : latticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
        subwalk.support ⊆ walk.support := by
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
      Adjacent (walk.getVert (j - 1)) (walk.getVert j) := by
    have hindex : j - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : j - 1 + 1 = j := by omega
    simpa [hsucc] using! hstep
  have hjUpper : (walk.getVert j).y = upper := by
    have hprev := hbeforeUpper (j - 1) (by omega)
    have hstep := corridor_nn_y_le_succ hadjUpper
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
      Adjacent (walk.getVert i) (walk.getVert (i + 1)) := by
    have hindex : i < walk.length := lt_of_lt_of_le hiltj hj.1
    exact walk.adj_getVert_succ hindex
  have hafterLower : lower < (walk.getVert (i + 1)).y := by
    have hnot := Nat.findGreatest_is_greatest (P := lowerHit)
      (show i < i + 1 by omega) (show i + 1 ≤ j by omega)
    dsimp [lowerHit] at hnot
    omega
  have hiEq : (walk.getVert i).y = lower := by
    dsimp [lowerHit] at hiLower
    have hstep := corridor_nn_y_le_succ hadjLower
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
  obtain ⟨subwalk, hsubBand, hsubSupport⟩ :=
    corridor_nn_walk_interval_band walk hij hband
  exact ⟨walk.getVert i, walk.getVert j, subwalk,
    hiEq, by simpa [upper] using hjUpper, walk.getVert_mem_support i,
    hsubBand, hsubSupport⟩


theorem corridor_nn_restrict_y {a b : LatticePoint}
    (w : latticeGraph.Walk a b) {lo hi : ℕ}
    (hlt : lo < hi) (ha : a.y ≤ lo) (hb : hi ≤ b.y) :
    ∃ c d, ∃ v : latticeGraph.Walk c d,
      c.y = lo ∧ d.y = hi ∧
      (∀ p ∈ v.support, lo ≤ p.y ∧ p.y ≤ hi) ∧ v.support ⊆ w.support := by
  obtain ⟨c, d, v, hc, hd, _, hv, hsub⟩ :=
    exists_corridor_nn_band_subwalk w (lower := lo) (B := hi - lo + 1)
      (by omega) ha (by omega)
  refine ⟨c, d, v, hc, by omega, ?_, hsub⟩
  intro p hp
  have h := hv p hp
  rcases h with ⟨hlo, hhi⟩
  exact ⟨hlo, by omega⟩

theorem corridor_nn_restrict_x {a b : LatticePoint}
    (w : latticeGraph.Walk a b) {lo hi : ℕ}
    (hlt : lo < hi) (ha : a.x ≤ lo) (hb : hi ≤ b.x) :
    ∃ c d, ∃ v : latticeGraph.Walk c d,
      c.x = lo ∧ d.x = hi ∧
      (∀ p ∈ v.support, lo ≤ p.x ∧ p.x ≤ hi) ∧ v.support ⊆ w.support := by
  obtain ⟨c, d, v, hc, hd, hv, hsub⟩ :=
    corridor_nn_restrict_y (w.map corridorTransposeGraphHom) hlt ha hb
  refine ⟨corridorTranspose c, corridorTranspose d,
    v.map corridorTransposeGraphHom, hc, hd, ?_, ?_⟩
  · intro p hp
    erw [SimpleGraph.Walk.support_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hv q hq
  · intro p hp
    erw [SimpleGraph.Walk.support_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have h := hsub hq
    erw [SimpleGraph.Walk.support_map, List.mem_map] at h
    obtain ⟨r, hr, heq⟩ := h
    change corridorTranspose r = q at heq
    change corridorTranspose q ∈ w.support
    rw [← heq, corridorTranspose_twice]
    exact hr

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBridgeIntersection -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

/-- The paper's common-subrectangle argument, on the original unit-edge walks. -/
theorem CorridorRectangle.bridge_crossing_intersects (Q T : CorridorRectangle)
    (hbottom : 0 < Q.bottom) (hheight : Q.bottom < Q.top)
    (hwidth : T.left < T.right)
    (hleft : Q.left ≤ T.left) (hright : T.right ≤ Q.right)
    (hlow : T.bottom ≤ Q.bottom) (hhigh : Q.top ≤ T.top)
    {a b c d : LatticePoint} (w : latticeGraph.Walk a b)
    (v : latticeGraph.Walk c d)
    (ha : a.x = Q.left) (hb : b.x = Q.right)
    (hc : c.y = T.bottom) (hd : d.y = T.top)
    (hw : ∀ p ∈ w.support, Q.Contains p)
    (hv : ∀ p ∈ v.support, T.Contains p) :
    ∃ p, p ∈ w.support ∧ p ∈ v.support := by
  obtain ⟨a', b', w', ha', hb', hw', hws⟩ :=
    corridor_nn_restrict_x w hwidth (by omega) (by omega)
  obtain ⟨c', d', v', hc', hd', hv', hvs⟩ :=
    corridor_nn_restrict_y v hheight (by omega) (by omega)
  let R : CorridorRectangle :=
    ⟨T.left, T.right, Q.bottom, Q.top, T.horizontal, Q.vertical⟩
  have hwR : ∀ p ∈ w'.support, R.Contains p := by
    intro p hp
    exact ⟨(hw' p hp).1, (hw' p hp).2,
      (hw p (hws hp)).2.2.1, (hw p (hws hp)).2.2.2⟩
  have hvR : ∀ p ∈ v'.support, R.Contains p := by
    intro p hp
    exact ⟨(hv p (hvs hp)).1, (hv p (hvs hp)).2.1,
      (hv' p hp).1, (hv' p hp).2⟩
  obtain ⟨p, hpw, hpv⟩ := R.horizontal_vertical_walks_intersect
    hbottom w' v' ha' hb' hc' hd' hwR hvR
  exact ⟨p, hws hpw, hvs hpv⟩

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorAdjacentConnection -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section

/-- Connect the actual chosen crossings through the paper's adjacent-square
bridge. The output uses only vertices of those three original safe walks. -/
theorem adjacentSquareBridge_connects {N α : ℝ} (hα : 0 ≤ α) {t u : ℕ}
    (htu : t ≤ u)
    (hoverlap : (corridorSquare N α u).left ≤ (corridorSquare N α t).right)
    (hwidth : (corridorSquare N α u).left < (corridorSquare N α t).right)
    (hh : 0 < squareHalfSide N) (ht : squareHalfSide N < t)
    {a b c d e f : LatticePoint}
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (ha : a.x = (corridorSquare N α t).left)
    (hb : b.x = (corridorSquare N α t).right)
    (he : e.x = (corridorSquare N α u).left)
    (hf : f.x = (corridorSquare N α u).right)
    (hc : c.y = (adjacentSquareBridge N α t u htu hoverlap).bottom)
    (hd : d.y = (adjacentSquareBridge N α t u htu hoverlap).top)
    (hl : ∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p)
    (hm : ∀ p ∈ bridge.walk.support,
      (adjacentSquareBridge N α t u htu hoverlap).Contains p)
    (hr : ∀ p ∈ right.walk.support, (corridorSquare N α u).Contains p) :
    ∃ joined : CorridorSafeWalk a f, ∀ p ∈ joined.walk.support,
      p ∈ left.walk.support ∨ p ∈ bridge.walk.support ∨ p ∈ right.walk.support := by
  have hmono := squareCenter_mono hα htu
  obtain ⟨p, hpl, hpm⟩ := (corridorSquare N α t).bridge_crossing_intersects
    (adjacentSquareBridge N α t u htu hoverlap)
    (by dsimp [corridorSquare]; omega)
    (by dsimp [corridorSquare]; omega) hwidth
    (by dsimp [corridorSquare, adjacentSquareBridge]; omega) (by rfl)
    (by rfl) (by dsimp [corridorSquare, adjacentSquareBridge]; omega)
    left.walk bridge.walk ha hb hc hd hl hm
  obtain ⟨q, hqr, hqm⟩ := (corridorSquare N α u).bridge_crossing_intersects
    (adjacentSquareBridge N α t u htu hoverlap)
    (by dsimp [corridorSquare]; omega)
    (by dsimp [corridorSquare]; omega) hwidth
    (by rfl) (by dsimp [corridorSquare, adjacentSquareBridge]; omega)
    (by dsimp [corridorSquare, adjacentSquareBridge]; omega) (by rfl)
    right.walk bridge.walk he hf hc hd hr hm
  exact corridor_safe_three_walk_bridge left bridge right hpl hpm hqm hqr

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorAdjacentProduction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section

theorem eventually_square_geometry_inputs :
    ∀ᶠ N : ℝ in Filter.atTop, 12 ≤ squareHalfSide N ∧
      ∀ α ∈ algebraicCorridorSlopeInterval, ∀ t : ℕ, N ≤ (t : ℝ) →
        squareHalfSide N < t ∧ squareHalfSide N ≤ squareCenter α t := by
  filter_upwards [eventually_large_domain, eventually_squareHalfSide_bounds,
    eventually_C_mul_nineTenths_lt_squareHalfSide 12] with N hdom hside hlarge
  have hpow : (1 : ℝ) ≤ N ^ (9 / 10 : ℝ) :=
    Real.one_le_rpow hdom.1.le (by norm_num)
  have hh : 12 ≤ squareHalfSide N := by
    have hr : (12 : ℝ) ≤ squareHalfSide N := by nlinarith
    exact_mod_cast hr
  refine ⟨hh, ?_⟩
  intro α hα t ht
  have hhtR : (squareHalfSide N : ℝ) < t := by
    have h := hside.2.1
    linarith [hdom.1]
  have hht : squareHalfSide N < t := by exact_mod_cast hhtR
  have hαone : (1 : ℝ) ≤ α := by
    have h : (4 / 3 : ℝ) < α := hα.1
    linarith
  have htc : t ≤ squareCenter α t := Nat.le_floor (by
    have h := mul_le_mul_of_nonneg_right hαone (show (0 : ℝ) ≤ t by positivity)
    simpa using h)
  exact ⟨hht, hht.le.trans htc⟩

/-- Produce and consume the actual vertical bridge, joining any chosen safe
horizontal crossings of consecutive squares. All output vertices remain in
the original direction corridor. -/
theorem eventually_adjacent_crossings_connected :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance N α → ∀ t u : ℕ,
      N ≤ (t : ℝ) → (u : ℝ) ≤ 2 * N → t ≤ u → u - t ≤ squareStep N →
      ∀ {a b e f : LatticePoint} (left : CorridorSafeWalk a b)
        (right : CorridorSafeWalk e f),
      a.x = (corridorSquare N α t).left → b.x = (corridorSquare N α t).right →
      e.x = (corridorSquare N α u).left → f.x = (corridorSquare N α u).right →
      (∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p) →
      (∀ p ∈ right.walk.support, (corridorSquare N α u).Contains p) →
      ∃ joined : CorridorSafeWalk a f,
        ∀ p ∈ joined.walk.support, directionCorridor N α p := by
  filter_upwards [eventually_square_geometry_inputs,
    eventually_adjacentSquareBridge_safe_vertical, eventually_corridorSquare_contained,
    eventually_adjacentSquareBridge_contained] with N hgeom hvert hsquare hbridge
  intro α hα havoid t u ht hu htu hstep a b e f left right ha hb he hf hl hr
  have htuR : (t : ℝ) ≤ u := by exact_mod_cast htu
  have htMax : (t : ℝ) ≤ 2 * N := htuR.trans hu
  have huMin : N ≤ (u : ℝ) := ht.trans htuR
  obtain ⟨hht, hcenter⟩ := hgeom.2 α hα t ht
  obtain ⟨hoverlap, hgap⟩ :=
    adjacent_square_horizontal_overlap hα htu hstep hgeom.1 hcenter
  have hhR : (12 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hgeom.1
  have hwidth : (corridorSquare N α u).left < (corridorSquare N α t).right := by
    have hR : ((corridorSquare N α u).left : ℝ) <
        (corridorSquare N α t).right := by linarith
    exact_mod_cast hR
  obtain ⟨c, d, hc, hd, w, hw⟩ :=
    hvert α hα havoid t u ht htMax htu hoverlap hstep hcenter
  let bridge : CorridorSafeWalk c d := ⟨w, fun p hp => (hw p hp).2⟩
  have hα0 : 0 ≤ α := by
    have h : (4 / 3 : ℝ) < α := hα.1
    linarith
  obtain ⟨joined, hj⟩ := adjacentSquareBridge_connects hα0 htu hoverlap hwidth
    (by omega) hht left bridge right ha hb he hf hc hd hl
      (fun p hp => (hw p hp).1) hr
  refine ⟨joined, ?_⟩
  intro p hp
  rcases hj p hp with hp | hp | hp
  · exact (hsquare α hα t ht htMax p (hl p hp)).1
  · exact hbridge α hα t u ht htMax htu hoverlap hstep p (hw p hp).1
  · exact (hsquare α hα u huMin hu p (hr p hp)).1

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorHeightGrid -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

/-- Index of the final selected height; add the endpoint only if needed. -/
def heightGridLast (N s : ℕ) : ℕ := N / s + if N % s = 0 then 0 else 1

/-- The paper's heights N, N+s, ... together with the final height 2N.
Only indices up to heightGridLast are selected. -/
def heightGrid (N s i : ℕ) : ℕ := min (N + i * s) (2 * N)

theorem heightGrid_bounds (N s i : ℕ) :
    N ≤ heightGrid N s i ∧ heightGrid N s i ≤ 2 * N := by
  dsimp [heightGrid]
  omega

@[simp] theorem heightGrid_zero (N s : ℕ) : heightGrid N s 0 = N := by
  simp [heightGrid]
  omega

theorem heightGrid_step (N s i : ℕ) :
    heightGrid N s i ≤ heightGrid N s (i + 1) ∧
      heightGrid N s (i + 1) - heightGrid N s i ≤ s := by
  simp only [heightGrid, Nat.add_mul, Nat.one_mul]
  omega

theorem heightGrid_last (N s : ℕ) (hs : 0 < s) :
    heightGrid N s (heightGridLast N s) = 2 * N := by
  have hmod := Nat.mod_lt N hs
  have hdiv := Nat.mod_add_div N s
  have hprod : N ≤ heightGridLast N s * s := by
    unfold heightGridLast
    split_ifs with h
    · simp only [Nat.add_zero]
      nlinarith
    · simp only [Nat.add_mul, Nat.one_mul]
      nlinarith
  dsimp [heightGrid]
  omega

/-- Every entry before the last is precisely the untruncated arithmetic grid. -/
theorem heightGrid_before_last (N s i : ℕ) (hi : i < heightGridLast N s) :
    heightGrid N s i = N + i * s ∧ N + i * s < 2 * N := by
  have hdiv := Nat.mod_add_div N s
  have hprod : i * s < N := by
    unfold heightGridLast at hi
    split_ifs at hi with h
    · have hi' : i + 1 ≤ N / s := by omega
      have hmul := Nat.mul_le_mul_right s hi'
      have hs : 0 < s := by
        by_contra hn
        have hz : s = 0 := by omega
        simp [hz] at hi
      simp only [Nat.add_mul, Nat.one_mul] at hmul
      nlinarith
    · have hi' : i ≤ N / s := by omega
      have hmul := Nat.mul_le_mul_right s hi'
      have hmod : 0 < N % s := by omega
      nlinarith
  constructor
  · exact min_eq_left (by omega)
  · omega

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorFiniteChain -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

/-- Concatenate the actual crossing-to-crossing connections, reversing only
the supplied horizontal crossing to match its right endpoint. -/
theorem corridor_finite_crossing_chain (P : LatticePoint → Prop)
    (a b : ℕ → LatticePoint) (crossing : ∀ i, CorridorSafeWalk (a i) (b i))
    (hc : ∀ i p, p ∈ (crossing i).walk.support → P p)
    (hlink : ∀ i, ∃ v : CorridorSafeWalk (a i) (b (i + 1)),
      ∀ p ∈ v.walk.support, P p) :
    ∀ n, ∃ v : CorridorSafeWalk (b 0) (b n), ∀ p ∈ v.walk.support, P p := by
  intro n
  induction n with
  | zero =>
      refine ⟨⟨SimpleGraph.Walk.nil, ?_⟩, ?_⟩
      · intro p hp
        have he : p = b 0 := by simpa using hp
        subst p
        exact (crossing 0).safe _ (crossing 0).walk.end_mem_support
      · intro p hp
        have he : p = b 0 := by simpa using hp
        subst p
        exact hc 0 _ (crossing 0).walk.end_mem_support
  | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨link, hlink⟩ := hlink n
      let w := (v.walk.append (crossing n).walk.reverse).append link.walk
      have hmem : ∀ p ∈ w.support,
          p ∈ v.walk.support ∨ p ∈ (crossing n).walk.support ∨ p ∈ link.walk.support := by
        intro p hp
        simp only [w, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
        tauto
      have hsafe : ∀ p ∈ w.support, SafePoint p := by
        intro p hp
        rcases hmem p hp with hp | hp | hp
        · exact v.safe p hp
        · exact (crossing n).safe p hp
        · exact link.safe p hp
      refine ⟨⟨w, hsafe⟩, ?_⟩
      intro p hp
      rcases hmem p hp with hp | hp | hp
      · exact hv p hp
      · exact hc n p hp
      · exact hlink p hp

namespace CorridorScale

/-- Every finite prefix of the paper's selected-height crossings is connected
inside the same direction corridor. In particular take heightGridLast to
reach the added endpoint at height 2N. -/
theorem eventually_heightGrid_crossings_connected :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance N α → ∀ M : ℕ, (M : ℝ) = N →
      ∀ (a b : ℕ → LatticePoint) (crossing : ∀ i, CorridorSafeWalk (a i) (b i)),
      (∀ i, (a i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).left) →
      (∀ i, (b i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).right) →
      (∀ i p, p ∈ (crossing i).walk.support →
        (corridorSquare N α (heightGrid M (squareStep N) i)).Contains p) →
      ∀ n, ∃ v : CorridorSafeWalk (b 0) (b n),
        ∀ p ∈ v.walk.support, directionCorridor N α p := by
  filter_upwards [eventually_adjacent_crossings_connected,
    eventually_corridorSquare_contained] with N hconnect hcont
  intro α hα havoid M hM a b crossing ha hb hc
  have hlow (i : ℕ) : N ≤ (heightGrid M (squareStep N) i : ℝ) := by
    conv_lhs => rw [← hM]
    exact_mod_cast (heightGrid_bounds M (squareStep N) i).1
  have hhigh (i : ℕ) : (heightGrid M (squareStep N) i : ℝ) ≤ 2 * N := by
    conv_rhs => rw [← hM]
    exact_mod_cast (heightGrid_bounds M (squareStep N) i).2
  apply corridor_finite_crossing_chain (directionCorridor N α) a b crossing
  · intro i p hp
    exact (hcont α hα _ (hlow i) (hhigh i) p (hc i p hp)).1
  · intro i
    obtain ⟨hmono, hstep⟩ := heightGrid_step M (squareStep N) i
    exact hconnect α hα havoid _ _ (hlow i) (hhigh (i + 1)) hmono hstep
      (crossing i) (crossing (i + 1)) (ha i) (hb i) (ha (i + 1)) (hb (i + 1))
      (hc i) (hc (i + 1))

theorem eventually_heightGrid_safe_chain :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance N α → ∀ M : ℕ, (M : ℝ) = N →
      ∃ (a b : ℕ → LatticePoint) (crossing : ∀ i, CorridorSafeWalk (a i) (b i)),
      (∀ i, (a i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).left) ∧
      (∀ i, (b i).x = (corridorSquare N α (heightGrid M (squareStep N) i)).right) ∧
      (∀ i p, p ∈ (crossing i).walk.support →
        (corridorSquare N α (heightGrid M (squareStep N) i)).Contains p) ∧
      ∀ n, ∃ v : CorridorSafeWalk (b 0) (b n),
        ∀ p ∈ v.walk.support, directionCorridor N α p := by
  filter_upwards [eventually_heightGrid_crossings_connected,
    eventually_corridorSquare_safe_horizontal] with N hchain hprod
  intro α hα havoid M hM
  have hex (i : ℕ) :
      (corridorSquare N α (heightGrid M (squareStep N) i)).SafeHorizontalCrossing := by
    apply hprod α hα havoid
    · conv_lhs => rw [← hM]
      exact_mod_cast (heightGrid_bounds M (squareStep N) i).1
    · conv_rhs => rw [← hM]
      exact_mod_cast (heightGrid_bounds M (squareStep N) i).2
  choose a b ha hb w hw using hex
  let crossing (i : ℕ) : CorridorSafeWalk (a i) (b i) :=
    ⟨w i, fun p hp => (hw i p hp).2⟩
  have hc : ∀ i p, p ∈ (crossing i).walk.support →
      (corridorSquare N α (heightGrid M (squareStep N) i)).Contains p :=
    fun i p hp => (hw i p hp).1
  exact ⟨a, b, crossing, ha, hb, hc,
    hchain α hα havoid M hM a b crossing ha hb hc⟩

end CorridorScale
end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorDyadicComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter Set

/-- The exact function differentiated in the paper's scale comparison. -/
def corridorLogPenalty (t : ℝ) : ℝ := t / (20000 * Real.log t)

theorem corridorLogPenalty_hasDerivAt {t : ℝ} (ht : 0 < t)
    (hlog : 0 < Real.log t) :
    HasDerivAt corridorLogPenalty
      ((Real.log t - 1) / (20000 * (Real.log t) ^ 2)) t := by
  have h := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht.ne').const_mul 20000)
    (show 20000 * Real.log t ≠ 0 by positivity)
  convert h using 1 <;> try rfl
  simp only [id_eq]
  field_simp

theorem corridorLogPenalty_derivative_bounds {t : ℝ} (hlog : 2 ≤ Real.log t) :
    0 < (Real.log t - 1) / (20000 * (Real.log t) ^ 2) ∧
      (Real.log t - 1) / (20000 * (Real.log t) ^ 2) < 1 / 2 := by
  have hden : 0 < 20000 * (Real.log t) ^ 2 := by positivity
  constructor
  · exact div_pos (by linarith) hden
  · apply (div_lt_iff₀ hden).mpr
    nlinarith [sq_nonneg (Real.log t - 1)]

theorem corridorLogPenalty_increment {a b : ℝ}
    (ha : Real.exp 2 ≤ a) (hab : a < b) :
    0 < corridorLogPenalty b - corridorLogPenalty a ∧
      corridorLogPenalty b - corridorLogPenalty a < (b - a) / 2 := by
  have hpoint (x : ℝ) (hx : a ≤ x) : 0 < x ∧ 2 ≤ Real.log x := by
    have hp : 0 < x := (Real.exp_pos 2).trans_le (ha.trans hx)
    refine ⟨hp, ?_⟩
    have h := Real.log_le_log (Real.exp_pos 2) (ha.trans hx)
    simpa using h
  have hderiv (x : ℝ) (hx : a ≤ x) :=
    corridorLogPenalty_hasDerivAt (hpoint x hx).1 (by linarith [(hpoint x hx).2])
  have hcont : ContinuousOn corridorLogPenalty (Icc a b) :=
    fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope corridorLogPenalty
    (fun t => (Real.log t - 1) / (20000 * (Real.log t) ^ 2)) hab hcont
    (fun x hx => hderiv x hx.1.le)
  have hbds := corridorLogPenalty_derivative_bounds (hpoint c hc.1.le).2
  rw [heq] at hbds
  have hd : 0 < b - a := sub_pos.mpr hab
  exact ⟨by have h := (lt_div_iff₀ hd).mp hbds.1; linarith,
    by have h := (div_lt_iff₀ hd).mp hbds.2; linarith⟩

theorem corridor_width_eq_exp {N : ℝ} (hN : 0 < N) :
    N * rho N = Real.exp (ell N - corridorLogPenalty (ell N)) := by
  rw [Real.exp_sub, exp_ell hN]
  simp only [rho, corridorLogPenalty, L, Real.exp_neg, div_eq_mul_inv, neg_mul]

theorem eventually_dyadic_corridor_width_ratio :
    ∀ᶠ N : ℝ in atTop,
      Real.sqrt 2 < (2 * N * rho (2 * N)) / (N * rho N) ∧
      (2 * N * rho (2 * N)) / (N * rho N) < 2 := by
  filter_upwards [eventually_large_domain,
    ell_tendsto.eventually_ge_atTop (Real.exp 2)] with N hdom hell
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hell2 : ell (2 * N) = Real.log 2 + ell N := by
    exact Real.log_mul (by norm_num) hN.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinc := corridorLogPenalty_increment hell (show ell N < ell (2 * N) by
    rw [hell2]; linarith)
  rw [corridor_width_eq_exp (by positivity : 0 < 2 * N),
    corridor_width_eq_exp hN, ← Real.exp_sub]
  constructor
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_lt_exp.mpr
    rw [hell2] at hinc ⊢
    linarith
  · conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_lt_exp.mpr
    rw [hell2] at hinc ⊢
    linarith

theorem eventually_dyadic_squareHalfSide_comparison :
    ∀ᶠ N : ℝ in atTop,
      squareHalfSide N ≤ squareHalfSide (2 * N) ∧
      squareHalfSide (2 * N) ≤ 3 * squareHalfSide N := by
  filter_upwards [eventually_dyadic_corridor_width_ratio,
    eventually_squareHalfSide_bounds, eventually_large_domain] with N hratio hside hdom
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hw : 0 < N * rho N := mul_pos hN (Real.exp_pos _)
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlo := (lt_div_iff₀ hw).mp (hsqrt.trans hratio.1)
  have hhi := (div_lt_iff₀ hw).mp hratio.2
  constructor
  · apply Nat.floor_mono
    linarith
  · have hf : (squareHalfSide (2 * N) : ℝ) ≤ 2 * N * rho (2 * N) / 100 :=
      Nat.floor_le (by have hr : 0 < rho (2 * N) := Real.exp_pos _; positivity)
    have hf' : N * rho N / 100 < (squareHalfSide N : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hh : (10 : ℝ) ≤ squareHalfSide N := by exact_mod_cast hside.1
    have hr : (squareHalfSide (2 * N) : ℝ) ≤ 3 * (squareHalfSide N : ℝ) :=
      by nlinarith
    exact_mod_cast hr

theorem eventually_dyadic_bridge_width :
    ∀ᶠ N : ℝ in atTop,
      (2 * N) ^ (9 / 10 : ℝ) < 2 * (squareHalfSide N : ℝ) + 1 := by
  filter_upwards [eventually_large_domain,
    eventually_C_mul_nineTenths_lt_squareHalfSide 2] with N hdom hsize
  have hN : 0 ≤ N := (zero_lt_one.trans hdom.1).le
  have htwo : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (9 / 10 : ℝ) ≤ 1)
    simpa using h
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN]
  have h := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hN (9 / 10 : ℝ))
  have hh : (0 : ℝ) ≤ squareHalfSide N := by positivity
  linarith

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorCrossScaleBridge -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter

/-- The paper's endpoint bridge: the smaller horizontal interval and the
larger vertical interval, with the same center at height 2N. -/
def crossScaleBridge (N α : ℝ) (t : ℕ) : CorridorRectangle where
  left := (corridorSquare N α t).left
  right := (corridorSquare N α t).right
  bottom := (corridorSquare (2 * N) α t).bottom
  top := (corridorSquare (2 * N) α t).top
  horizontal := (corridorSquare N α t).horizontal
  vertical := (corridorSquare (2 * N) α t).vertical

theorem crossScaleBridge_subset_large {N α : ℝ} {t : ℕ}
    (hh : squareHalfSide N ≤ squareHalfSide (2 * N)) {p : LatticePoint}
    (hp : (crossScaleBridge N α t).Contains p) :
    (corridorSquare (2 * N) α t).Contains p := by
  rcases hp with ⟨hl, hr, hb, ht⟩
  dsimp [CorridorRectangle.Contains, crossScaleBridge, corridorSquare] at hl hr hb ht ⊢
  exact ⟨by omega, by omega, hb, ht⟩

theorem eventually_crossScaleBridge_safe_vertical :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance (2 * N) α → ∀ t : ℕ, (t : ℝ) = 2 * N →
        (crossScaleBridge N α t).SafeVerticalCrossing := by
  have hdouble : Tendsto (fun N : ℝ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_dyadic_squareHalfSide_comparison,
    eventually_dyadic_bridge_width, eventually_squareHalfSide_bounds,
    hdouble.eventually eventually_square_geometry_inputs,
    hdouble.eventually eventually_corridorSquare_contained,
    hdouble.eventually eventually_contained_rectangle_crossings,
    eventually_large_domain] with N hcomp hwidth hside hgeom hcont hcross hdom
  intro α hα havoid t ht
  have hN : 0 < N := zero_lt_one.trans hdom.1
  have hcenter : squareHalfSide N ≤ squareCenter α t :=
    hcomp.1.trans (hgeom.2 α hα t ht.ge).2
  have hc : ∀ p, (crossScaleBridge N α t).Contains p → directionCorridor (2 * N) α p := by
    intro p hp
    exact (hcont α hα t ht.ge (by linarith) p
      (crossScaleBridge_subset_large hcomp.1 hp)).1
  apply (hcross α (crossScaleBridge N α t) havoid hc).2
  · dsimp [crossScaleBridge, corridorSquare]
    have hh := hside.1
    omega
  · have heq : (crossScaleBridge N α t).right - (crossScaleBridge N α t).left + 1 =
        2 * squareHalfSide N + 1 := by
      dsimp [crossScaleBridge, corridorSquare]
      omega
    rw [heq]
    exact_mod_cast hwidth.le

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorCrossScaleConnection -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter

theorem corridorSquare_subset_double {N α : ℝ} {t : ℕ}
    (hh : squareHalfSide N ≤ squareHalfSide (2 * N)) {p : LatticePoint}
    (hp : (corridorSquare N α t).Contains p) :
    (corridorSquare (2 * N) α t).Contains p := by
  rcases hp with ⟨hl, hr, hb, ht⟩
  dsimp [CorridorRectangle.Contains, corridorSquare] at hl hr hb ht ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Intersect the original horizontal crossings with the original nested
endpoint bridge, retaining their literal supports in the resulting safe walk. -/
theorem crossScaleBridge_connects {N α : ℝ} {t : ℕ}
    (hh : 0 < squareHalfSide N)
    (hmono : squareHalfSide N ≤ squareHalfSide (2 * N))
    (ht : squareHalfSide (2 * N) < t)
    {a b c d e f : LatticePoint}
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (ha : a.x = (corridorSquare N α t).left)
    (hb : b.x = (corridorSquare N α t).right)
    (he : e.x = (corridorSquare (2 * N) α t).left)
    (hf : f.x = (corridorSquare (2 * N) α t).right)
    (hc : c.y = (crossScaleBridge N α t).bottom)
    (hd : d.y = (crossScaleBridge N α t).top)
    (hl : ∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p)
    (hm : ∀ p ∈ bridge.walk.support, (crossScaleBridge N α t).Contains p)
    (hr : ∀ p ∈ right.walk.support, (corridorSquare (2 * N) α t).Contains p) :
    ∃ joined : CorridorSafeWalk a f, ∀ p ∈ joined.walk.support,
      p ∈ left.walk.support ∨ p ∈ bridge.walk.support ∨ p ∈ right.walk.support := by
  have hwidth : (crossScaleBridge N α t).left < (crossScaleBridge N α t).right := by
    dsimp [crossScaleBridge, corridorSquare]
    omega
  obtain ⟨p, hpl, hpm⟩ := (corridorSquare N α t).bridge_crossing_intersects
    (crossScaleBridge N α t)
    (by dsimp [corridorSquare]; omega) (by dsimp [corridorSquare]; omega)
    hwidth (by rfl) (by rfl)
    (by dsimp [crossScaleBridge, corridorSquare]; omega)
    (by dsimp [crossScaleBridge, corridorSquare]; omega)
    left.walk bridge.walk ha hb hc hd hl hm
  obtain ⟨q, hqr, hqm⟩ := (corridorSquare (2 * N) α t).bridge_crossing_intersects
    (crossScaleBridge N α t)
    (by dsimp [corridorSquare]; omega) (by dsimp [corridorSquare]; omega)
    hwidth
    (by dsimp [crossScaleBridge, corridorSquare]; omega)
    (by dsimp [crossScaleBridge, corridorSquare]; omega) (by rfl) (by rfl)
    right.walk bridge.walk he hf hc hd hr hm
  exact corridor_safe_three_walk_bridge left bridge right hpl hpm hqm hqr

theorem eventually_crossScale_crossings_connected :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance (2 * N) α → ∀ t : ℕ, (t : ℝ) = 2 * N →
      ∀ {a b e f : LatticePoint} (left : CorridorSafeWalk a b)
        (right : CorridorSafeWalk e f),
      a.x = (corridorSquare N α t).left → b.x = (corridorSquare N α t).right →
      e.x = (corridorSquare (2 * N) α t).left → f.x = (corridorSquare (2 * N) α t).right →
      (∀ p ∈ left.walk.support, (corridorSquare N α t).Contains p) →
      (∀ p ∈ right.walk.support, (corridorSquare (2 * N) α t).Contains p) →
      ∃ joined : CorridorSafeWalk a f,
        ∀ p ∈ joined.walk.support, directionCorridor (2 * N) α p := by
  have hdouble : Tendsto (fun N : ℝ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_crossScaleBridge_safe_vertical,
    eventually_dyadic_squareHalfSide_comparison, eventually_squareHalfSide_bounds,
    hdouble.eventually eventually_square_geometry_inputs,
    hdouble.eventually eventually_corridorSquare_contained,
    eventually_large_domain] with N hprod hcomp hside hgeom hcont hdom
  intro α hα havoid t ht a b e f left right ha hb he hf hl hr
  obtain ⟨c, d, hc, hd, w, hw⟩ := hprod α hα havoid t ht
  let bridge : CorridorSafeWalk c d := ⟨w, fun p hp => (hw p hp).2⟩
  have hhalf : squareHalfSide (2 * N) < t := (hgeom.2 α hα t ht.ge).1
  have hh : 0 < squareHalfSide N := by have h := hside.1; omega
  obtain ⟨joined, hj⟩ := crossScaleBridge_connects hh hcomp.1 hhalf
    left bridge right ha hb he hf hc hd hl (fun p hp => (hw p hp).1) hr
  refine ⟨joined, ?_⟩
  intro p hp
  apply (hcont α hα t ht.ge (by linarith [hdom.1]) p ?_).1
  rcases hj p hp with hp | hp | hp
  · exact corridorSquare_subset_double hcomp.1 (hl p hp)
  · exact crossScaleBridge_subset_large hcomp.1 (hw p hp).1
  · exact hr p hp

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorScalePiece -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter

/-- The actual first and last selected crossings, together with their finite
connection at one scale. The crossings are retained for cross-scale gluing. -/
structure CorridorScalePiece (N α : ℝ) (M : ℕ) where
  firstLeft : LatticePoint
  firstRight : LatticePoint
  lastLeft : LatticePoint
  lastRight : LatticePoint
  first : CorridorSafeWalk firstLeft firstRight
  last : CorridorSafeWalk lastLeft lastRight
  first_left : firstLeft.x = (corridorSquare N α M).left
  first_right : firstRight.x = (corridorSquare N α M).right
  last_left : lastLeft.x = (corridorSquare N α (2 * M)).left
  last_right : lastRight.x = (corridorSquare N α (2 * M)).right
  first_contains : ∀ p ∈ first.walk.support, (corridorSquare N α M).Contains p
  last_contains : ∀ p ∈ last.walk.support, (corridorSquare N α (2 * M)).Contains p
  spine : CorridorSafeWalk firstRight lastRight
  spine_corridor : ∀ p ∈ spine.walk.support, directionCorridor N α p

theorem eventually_scalePiece_exists :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance N α → ∀ M : ℕ, (M : ℝ) = N →
        Nonempty (CorridorScalePiece N α M) := by
  filter_upwards [eventually_heightGrid_safe_chain, eventually_squareHalfSide_bounds]
    with N hchain hside
  intro α hα havoid M hM
  obtain ⟨a, b, crossing, ha, hb, hc, hpaths⟩ := hchain α hα havoid M hM
  let k := heightGridLast M (squareStep N)
  have hk : heightGrid M (squareStep N) k = 2 * M :=
    heightGrid_last M (squareStep N) hside.2.2
  obtain ⟨path, hp⟩ := hpaths k
  exact ⟨{
    firstLeft := a 0
    firstRight := b 0
    lastLeft := a k
    lastRight := b k
    first := crossing 0
    last := crossing k
    first_left := by simpa using ha 0
    first_right := by simpa using hb 0
    last_left := by simpa only [hk] using ha k
    last_right := by simpa only [hk] using hb k
    first_contains := by simpa using hc 0
    last_contains := by simpa only [hk] using hc k
    spine := path
    spine_corridor := hp }⟩

/-- The paper's finite within-scale connection followed by its endpoint bridge.
No walk or intersection input is requested beyond the two actual scale pieces. -/
theorem eventually_scalePieces_connect :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      DirectionAvoidance (2 * N) α → ∀ M : ℕ, (M : ℝ) = N →
      ∀ (small : CorridorScalePiece N α M) (large : CorridorScalePiece (2 * N) α (2 * M)),
      ∃ v : CorridorSafeWalk small.firstRight large.firstRight,
        ∀ p ∈ v.walk.support, directionCorridor N α p ∨ directionCorridor (2 * N) α p := by
  filter_upwards [eventually_crossScale_crossings_connected,
    eventually_corridorSquare_contained, eventually_large_domain] with N hconnect hcont hdom
  intro α hα havoid M hM small large
  have ht : ((2 * M : ℕ) : ℝ) = 2 * N := by simp [hM]
  obtain ⟨bridge, hb⟩ := hconnect α hα havoid (2 * M) ht small.last large.first
    small.last_left small.last_right large.first_left large.first_right
    small.last_contains large.first_contains
  let w := (small.spine.walk.append small.last.walk.reverse).append bridge.walk
  have hmem : ∀ p ∈ w.support,
      p ∈ small.spine.walk.support ∨ p ∈ small.last.walk.support ∨ p ∈ bridge.walk.support := by
    intro p hp
    simp only [w, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    tauto
  have hsafe : ∀ p ∈ w.support, SafePoint p := by
    intro p hp
    rcases hmem p hp with hp | hp | hp
    · exact small.spine.safe p hp
    · exact small.last.safe p hp
    · exact bridge.safe p hp
  refine ⟨⟨w, hsafe⟩, ?_⟩
  intro p hp
  rcases hmem p hp with hp | hp | hp
  · exact Or.inl (small.spine_corridor p hp)
  · exact Or.inl ((hcont α hα (2 * M) (by linarith [hdom.1]) ht.le p
      (small.last_contains p hp)).1)
  · exact Or.inr (hb p hp)

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorDyadicChain -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter

theorem eventually_scalePieces_connect_next :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      ∀ N' : ℝ, N' = 2 * N → DirectionAvoidance N' α →
      ∀ M M' : ℕ, (M : ℝ) = N → M' = 2 * M →
      ∀ (small : CorridorScalePiece N α M) (large : CorridorScalePiece N' α M'),
      ∃ v : CorridorSafeWalk small.firstRight large.firstRight,
        ∀ p ∈ v.walk.support, directionCorridor N α p ∨ directionCorridor N' α p := by
  filter_upwards [eventually_scalePieces_connect] with N h
  intro α hα N' hN' havoid M M' hM hM' small large
  subst N'
  subst M'
  exact h α hα havoid M hM small large

/-- Actual finite safe walks at all sufficiently large dyadic scales.
Each walk remembers its two possible containing direction corridors. -/
structure CorridorDyadicChain (α : ℝ) where
  base : ℕ
  endpoint : ℕ → LatticePoint
  segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1))
  segment_corridor : ∀ n p, p ∈ (segment n).walk.support →
    directionCorridor (dyadicScale (base + n)) α p ∨
    directionCorridor (dyadicScale (base + (n + 1))) α p
  endpoint_lower : ∀ n, dyadicScale (base + n) ≤ ((endpoint n).x : ℝ)

theorem exists_corridorDyadicChain {α : ℝ}
    (hα : α ∈ algebraicCorridorSlopeInterval)
    (havoid : ∀ᶠ j : ℕ in atTop, DirectionAvoidance (dyadicScale j) α) :
    Nonempty (CorridorDyadicChain α) := by
  have hdyadic : Tendsto dyadicScale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((hdyadic.eventually eventually_scalePiece_exists).and
      ((hdyadic.eventually eventually_scalePieces_connect_next).and havoid))
  have hcast (n : ℕ) : ((2 ^ (J + n) : ℕ) : ℝ) = dyadicScale (J + n) := by
    simp [dyadicScale]
  let piece (n : ℕ) : CorridorScalePiece (dyadicScale (J + n)) α (2 ^ (J + n)) :=
    Classical.choice ((hJ (J + n) (by omega)).1 α hα
      (hJ (J + n) (by omega)).2.2 (2 ^ (J + n)) (hcast n))
  have hnextR (n : ℕ) : dyadicScale (J + (n + 1)) = 2 * dyadicScale (J + n) := by
    simp only [dyadicScale, ← Nat.add_assoc, pow_succ]
    ring
  have hnextN (n : ℕ) : (2 : ℕ) ^ (J + (n + 1)) = 2 * 2 ^ (J + n) := by
    simp only [← Nat.add_assoc, pow_succ]
    omega
  have hsegments (n : ℕ) :
      ∃ v : CorridorSafeWalk (piece n).firstRight (piece (n + 1)).firstRight,
      ∀ p ∈ v.walk.support,
        directionCorridor (dyadicScale (J + n)) α p ∨
        directionCorridor (dyadicScale (J + (n + 1))) α p := by
    exact (hJ (J + n) (by omega)).2.1 α hα _ (hnextR n)
      (hJ (J + (n + 1)) (by omega)).2.2 _ _ (hcast n) (hnextN n)
      (piece n) (piece (n + 1))
  choose segment hsegment using hsegments
  refine ⟨⟨J, fun n => (piece n).firstRight, segment, hsegment, ?_⟩⟩
  intro n
  have hαone : (1 : ℝ) ≤ α := by
    have h : (4 / 3 : ℝ) < α := hα.1
    linarith
  have hc : 2 ^ (J + n) ≤ squareCenter α (2 ^ (J + n)) := Nat.le_floor (by
    have h := mul_le_mul_of_nonneg_right hαone
      (show (0 : ℝ) ≤ ((2 ^ (J + n) : ℕ) : ℝ) by positivity)
    simpa using h)
  rw [(piece n).first_right]
  change dyadicScale (J + n) ≤
    ((squareCenter α (2 ^ (J + n)) + squareHalfSide (dyadicScale (J + n)) : ℕ) : ℝ)
  rw [← hcast n]
  exact_mod_cast hc.trans (Nat.le_add_right _ _)

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorOriginalClose -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter MeasureTheory

theorem ae_corridorDyadicChain :
    ∀ᵐ α : ℝ ∂volume.restrict algebraicCorridorSlopeInterval,
      Nonempty (CorridorDyadicChain α) := by
  filter_upwards [ae_eventually_directionAvoidance, ae_restrict_mem (by
    exact measurableSet_Ioo : MeasurableSet algebraicCorridorSlopeInterval)]
    with α havoid hα
  exact exists_corridorDyadicChain hα havoid

theorem CorridorDyadicChain.scale_tendsto {α : ℝ} (chain : CorridorDyadicChain α) :
    Tendsto (fun n => dyadicScale (chain.base + n)) atTop atTop := by
  have hshift : Tendsto (fun n : ℕ => chain.base + n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun n hn => by omega⟩
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hshift

theorem CorridorDyadicChain.original_close {α : ℝ} (chain : CorridorDyadicChain α) :
    Erdos1212FullClose := by
  apply arbitrarily_far_safe_reachable_of_corridor_chain (chain.endpoint 0)
    chain.endpoint rfl chain.segment
  · exact (chain.segment 0).safe _ (chain.segment 0).walk.start_mem_support
  · intro bound
    obtain ⟨n, hn⟩ := (chain.scale_tendsto.eventually_ge_atTop (bound : ℝ)).exists
    refine ⟨n, Or.inl ?_⟩
    exact_mod_cast hn.trans (chain.endpoint_lower n)

/-- The original (weaker) problem now follows without an external producer
premise. This is not substituted for the stronger almost-everywhere simple-ray
and limiting-direction paper statement, which is still being assembled. -/
theorem erdos1212_fullClose_from_algebraic_corridors : Erdos1212FullClose := by
  have hμ : volume.restrict algebraicCorridorSlopeInterval ≠ 0 := by
    intro h
    exact algebraicCorridorSlopeInterval_volume_pos.ne' (Measure.restrict_eq_zero.mp h)
  letI : (ae (volume.restrict algebraicCorridorSlopeInterval)).NeBot := ae_neBot.mpr hμ
  obtain ⟨α, ⟨chain⟩⟩ := ae_corridorDyadicChain.exists
  exact chain.original_close

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorChainLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter

/-- Vertex carrier of the actual chosen finite connecting paths. -/
def CorridorDyadicChain.Support {α : ℝ} (chain : CorridorDyadicChain α) : Set LatticePoint :=
  {p | ∃ k, p ∈ (chain.segment k).walk.support}

/-- The paper's final finite-early-paths argument. An injective sequence in
the actual path union eventually leaves every early finite collection, so
its original coordinate ratio converges to the original alpha. -/
theorem CorridorDyadicChain.ratio_tendsto {α : ℝ} (chain : CorridorDyadicChain α)
    {P : ℕ → LatticePoint} (hP : Function.Injective P)
    (hmem : ∀ n, P n ∈ chain.Support) :
    Tendsto (fun n => (P n).x / ((P n).y : ℝ)) atTop (nhds α) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hr := (rho_tendsto_zero.comp chain.scale_tendsto).eventually
    (Iio_mem_nhds hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hr
  let early : Finset LatticePoint := (Finset.range K).biUnion
    (fun k => (chain.segment k).walk.support.toFinset)
  have hfinite : Set.Finite {n : ℕ | P n ∈ early} :=
    Set.Finite.preimage hP.injOn early.finite_toSet
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  refine ⟨B + 1, ?_⟩
  intro n hn
  obtain ⟨k, hk⟩ := hmem n
  have hkK : K ≤ k := by
    by_contra hnot
    have hearly : P n ∈ early := Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr (by omega), List.mem_toFinset.mpr hk⟩
    have hb : n ≤ B := hB hearly
    omega
  rw [Real.dist_eq]
  rcases chain.segment_corridor k (P n) hk with hc | hc
  · exact hc.2.2.2.2.trans_lt (hK k hkK)
  · exact hc.2.2.2.2.trans_lt (hK (k + 1) (by omega))

theorem CorridorDyadicChain.safe_of_mem_support {α : ℝ}
    (chain : CorridorDyadicChain α) {p : LatticePoint} (hp : p ∈ chain.Support) :
    SafePoint p := by
  obtain ⟨k, hk⟩ := hp
  exact (chain.segment k).safe p hk

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorPaperClose -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter MeasureTheory

/-- Actual edge union of the chosen finite paths, not the induced graph on
their vertex union. -/
def CorridorDyadicChain.EdgeUnion {α : ℝ} (chain : CorridorDyadicChain α)
    (p q : LatticePoint) : Prop := ∃ k, (chain.segment k).walk.toSubgraph.Adj p q

theorem CorridorDyadicChain.prefix_support {α : ℝ} (chain : CorridorDyadicChain α) :
    ∀ n p, p ∈ (corridorChainWalk chain.endpoint chain.segment n).support → p ∈ chain.Support := by
  intro n
  induction n with
  | zero =>
      intro p hp
      have he : p = chain.endpoint 0 := by simpa [corridorChainWalk] using hp
      subst p
      exact ⟨0, (chain.segment 0).walk.start_mem_support⟩
  | succ n ih =>
      intro p hp
      rw [show corridorChainWalk chain.endpoint chain.segment (n + 1) =
        (corridorChainWalk chain.endpoint chain.segment n).append (chain.segment n).walk by rfl,
        SimpleGraph.Walk.mem_support_append_iff] at hp
      rcases hp with hp | hp
      · exact ih p hp
      · exact ⟨n, hp⟩

theorem CorridorDyadicChain.prefix_edges {α : ℝ} (chain : CorridorDyadicChain α) :
    ∀ n p q, (corridorChainWalk chain.endpoint chain.segment n).toSubgraph.Adj p q →
      chain.EdgeUnion p q := by
  intro n
  induction n with
  | zero =>
      intro p q hp
      simp [corridorChainWalk, SimpleGraph.Walk.toSubgraph] at hp
  | succ n ih =>
      intro p q hp
      rw [show corridorChainWalk chain.endpoint chain.segment (n + 1) =
        (corridorChainWalk chain.endpoint chain.segment n).append (chain.segment n).walk by rfl,
        SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Subgraph.sup_adj] at hp
      rcases hp with hp | hp
      · exact ih p q hp
      · exact ⟨n, hp⟩

theorem CorridorDyadicChain.exists_ray {α : ℝ} (chain : CorridorDyadicChain α) :
    ∃ P : ℕ → LatticePoint, Function.Injective P ∧
      (∀ t, SafePoint (P t)) ∧ (∀ t, Adjacent (P t) (P (t + 1))) ∧
      (∀ t, P t ∈ chain.Support) ∧ (∀ t, chain.EdgeUnion (P t) (P (t + 1))) := by
  apply corridor_ray_of_arbitrarily_far_constrained_walks
    (chain.endpoint 0) chain.Support chain.EdgeUnion
  intro bound
  obtain ⟨n, hn⟩ := (chain.scale_tendsto.eventually_ge_atTop (bound : ℝ)).exists
  refine ⟨chain.endpoint n, Or.inl ?_, corridorChainWalk chain.endpoint chain.segment n, ?_,
    chain.prefix_edges n⟩
  · exact_mod_cast hn.trans (chain.endpoint_lower n)
  · intro p hp
    have hs := chain.prefix_support n p hp
    exact ⟨chain.safe_of_mem_support hs, hs⟩

theorem CorridorDyadicChain.paper_ray {α : ℝ} (chain : CorridorDyadicChain α) :
    AlgebraicCorridorRayAt α := by
  obtain ⟨P, hi, hs, ha, hm, _⟩ := chain.exists_ray
  exact ⟨P, hi, hs, ha, chain.ratio_tendsto hi hm⟩

/-- The complete displayed paper statement, from the original carriers and
the actual chosen crossing paths, with no external mathematical premise. -/
theorem algebraicCorridor_paper_close : AlgebraicCorridorPaperStatement := by
  filter_upwards [ae_corridorDyadicChain] with α hchain
  exact hchain.some.paper_ray

end
end Erdos1212Kernel.CorridorScale
end
