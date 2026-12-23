import Erdos1212Kernel.Part017
import Erdos1212Kernel.Part018
import Erdos1212Kernel.Part019
import Erdos1212Kernel.Part020

/- Erdos1212Kernel.TaoZetaArbitraryWidth -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Topology


theorem taoCanonicalResidualConstant_pos {a : Real} (ha : 0 < a) :
    0 < taoCanonicalResidualConstant a := by
  have hlog2 := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
  have hinv : 0 ≤ 1 / a := by positivity
  have hloga := Real.log_nonneg (by linarith : (1 : Real) ≤ 1 + 1 / a)
  unfold taoCanonicalResidualConstant
  positivity

/-- The full Littlewood width yields every fixed zero-free coefficient
at a sufficiently large height, without an unproved zero-free premise. -/
theorem exists_riemannZeta_zero_free_region_any_coefficient (c : Real) (hc : 0 < c) :
    ∃ T₀ : Real, ∀ (t β : Real), T₀ ≤ taoLogFrequency t →
      1 - c / Real.log (taoLogFrequency t) < β →
      riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  let a : Real := 100 * c
  let Q : Real := taoCanonicalResidualConstant a
  let D : Real := 100 * a * Q + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hQ : 0 < Q := taoCanonicalResidualConstant_pos ha
  have hD1 : 1 ≤ D := by
    have hm : 0 ≤ 100 * a * Q := by positivity
    dsimp [D]
    linarith only [hm]
  have hD : 0 < D := by linarith
  have hQsmall : Q / D ≤ 1 / (100 * a) := by
    apply (div_le_div_iff₀ hD (by positivity : 0 < 100 * a)).mpr
    dsimp [D]
    nlinarith only
  obtain ⟨δ, hδ, hpole⟩ := exists_norm_taoZetaLogDerivative_real_le_nine_eighth
  have hqt : Tendsto (fun T : Real => D * taoZeroFreeBaseRadius T / 4) atTop (nhds 0) := by
    simpa using (tendsto_taoZeroFreeBaseRadius.const_mul D).div_const 4
  have hqsmall : ∀ᶠ T : Real in atTop, D * taoZeroFreeBaseRadius T / 4 ≤ 1 / 2 :=
    ((tendsto_order.1 hqt).2 (1 / 2) (by norm_num)).mono (fun _ h => h.le)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    ((eventually_taoScaledNearbyFrequencyConditions D hD.le).and hqsmall)
  have hevent : ∀ᶠ T : Real in atTop, B ≤ T ∧ 1 ≤ T ∧
      1 < Real.log T ∧ max 1 (4000 * a) ≤ Real.log (Real.log T) ∧
      max (2 * a) (a / δ + 1) ≤ Real.log T ∧ Real.log 2 ≤ Real.log T := by
    filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (max 1 (4000 * a)),
      Real.tendsto_log_atTop.eventually_ge_atTop (max (2 * a) (a / δ + 1)),
      Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2)] with T hB hT hL hll hshift h2
    exact ⟨hB, hT, hL, hll, hshift, h2⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨T₀, ?_⟩
  intro t β ht hβ
  let T := taoLogFrequency t
  let T2 := taoLogFrequency (2 * t)
  let L := Real.log T
  let L2 := Real.log T2
  let η := a / L
  let σ := 1 + η
  obtain ⟨hBT, hT1, hL, hll, hshift, hlog2⟩ := hT₀ T ht
  have hTpos : 0 < T := by linarith
  have hT2eq : T2 = 2 * T := taoLogFrequency_two_mul t
  have hBT2 : B ≤ T2 := by rw [hT2eq]; linarith
  obtain ⟨hnear1, hqhalf1⟩ := hB T hBT
  obtain ⟨hnear2, hqhalf2⟩ := hB T2 hBT2
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hL2eq : L2 = Real.log 2 + L := by
    dsimp [L2]
    rw [hT2eq, Real.log_mul (by norm_num : (2 : Real) ≠ 0) hTpos.ne']
  have hLL2 : L ≤ L2 := by
    rw [hL2eq]
    have hlog2pos := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
    linarith
  have hL2upper : L2 ≤ 2 * L := by rw [hL2eq]; linarith
  have hL2strict : 1 < L2 := hL.trans_le hLL2
  have hL2pos : 0 < L2 := by linarith
  have hll1 : 1 ≤ Real.log L := (le_max_left _ _).trans hll
  have hll2 : 1 ≤ Real.log L2 := hll1.trans (Real.log_le_log hLpos hLL2)
  have hηpos : 0 < η := div_pos ha hLpos
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hηhalf : η ≤ 1 / 2 := by
    apply (div_le_iff₀ hLpos).mpr
    have hh := (le_max_left _ _).trans hshift
    linarith
  have hηδ : η < δ := by
    apply (div_lt_iff₀ hLpos).mpr
    have hh := (le_max_right _ _).trans hshift
    have hd := (div_le_iff₀ hδ).mp (show a / δ ≤ L - 1 by linarith)
    nlinarith only [hd, hδ]
  have hηlower2 : a / L2 ≤ η := div_le_div_of_nonneg_left ha.le hLpos hLL2
  have habs : |t| = 2 * Real.pi * T := by dsimp [T, taoLogFrequency]; field_simp
  have habs2 : |2 * t| = 2 * Real.pi * T2 := by dsimp [T2, taoLogFrequency]; field_simp
  have hqimag1 : D * taoZeroFreeBaseRadius T / 4 < |t| := by
    rw [habs]
    nlinarith only [hqhalf1, hT1, Real.pi_gt_three]
  have hqimag2 : D * taoZeroFreeBaseRadius T2 / 4 < |2 * t| := by
    rw [habs2]
    have hT21 : 1 ≤ T2 := by rw [hT2eq]; linarith only [hT1]
    nlinarith only [hqhalf2, hT21, Real.pi_gt_three]
  obtain ⟨R1, G1, hR1, _hG1, heq1, hE1⟩ := exists_taoScaledAdjustedResidual_common_shift
    D t η a hD ha hL hll1 hqhalf1 hηhalf hqimag1 le_rfl hnear1
  obtain ⟨R2, G2, hR2, _hG2, heq2, hE2⟩ := exists_taoScaledAdjustedResidual_common_shift
    D (2 * t) η a hD ha hL2strict hll2 hqhalf2 hηhalf hqimag2 hηlower2 hnear2
  have hR1pos : 0 < R1 :=
    (div_pos (mul_pos hD (taoZeroFreeBaseRadius_pos hL)) (by norm_num)).trans hR1.1
  have hR2pos : 0 < R2 :=
    (div_pos (mul_pos hD (taoZeroFreeBaseRadius_pos hL2strict)) (by norm_num)).trans hR2.1
  intro hzero
  have hβone : β < 1 := by simpa using taoZetaZero_re_lt_one hzero
  have hβσ : β < σ := hβone.trans hσ
  let g := σ - β
  have hg : 0 < g := sub_pos.mpr hβσ
  have hac : c = a / 100 := by dsimp [a]; ring
  have hgupper : g < 101 * a / (100 * L) := by
    calc
      g < η + c / L := by dsimp [g, σ]; linarith only [hβ]
      _ = 101 * a / (100 * L) := by rw [hac]; dsimp [η]; ring
  have hkernel : 4 * (101 * a / (100 * L)) ≤ D * taoZeroFreeBaseRadius T / 8 := by
    have hlllarge : 4000 * a ≤ Real.log L := (le_max_right _ _).trans hll
    have hbasepos := (taoZeroFreeBaseRadius_pos hL).le
    have hbaseD : taoZeroFreeBaseRadius T ≤ D * taoZeroFreeBaseRadius T := by
      nlinarith only [hD1, hbasepos]
    apply le_trans _ (div_le_div_of_nonneg_right hbaseD (by norm_num : (0 : Real) ≤ 8))
    unfold taoZeroFreeBaseRadius
    change 4 * (101 * a / (100 * L)) ≤ Real.log L / (100 * L) / 8
    rw [div_div]
    apply (le_div_iff₀ (show 0 < (100 * L) * 8 by positivity)).mpr
    have heq : (4 * (101 * a / (100 * L))) * ((100 * L) * 8) = 3232 * a := by
      field_simp [hLpos.ne']
      <;> ring
    rw [heq]
    linarith only [hlllarge, ha]
  have hquarter : 4 * (σ - β) ≤ R1 := by
    change 4 * g ≤ R1
    linarith [hR1.1]
  have hρmem : (β : Complex) + (t : Complex) * Complex.I ∈
      closedBall ((σ : Complex) + (t : Complex) * Complex.I) R1 := by
    rw [mem_closedBall, dist_same_imaginary_part, abs_of_pos (sub_pos.mpr hβσ)]
    linarith
  have hreal := hpole σ hσ (by simpa only [σ, add_sub_cancel_left] using hηδ)
  have hrep := fifteen_div_four_gap_le_sharpRealCenter_and_adjustedResidualNorm hσ hR1pos hR2pos
    (closedBall_avoids_one_of_radius_lt_abs_imaginary (hR1.2.trans hqimag1))
    (closedBall_avoids_one_of_radius_lt_abs_imaginary (hR2.2.trans hqimag2))
    hβσ hzero hρmem hquarter hreal heq1 heq2
  have hE1upper : ‖logDeriv G1 ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤ L / (100 * a) := by
    have hh := hE1.trans (mul_le_mul_of_nonneg_right hQsmall hLpos.le)
    convert hh using 1 <;> ring
  have hE2upper : ‖logDeriv G2 ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)‖ ≤
      2 * L / (100 * a) := by
    have hh := hE2.trans (mul_le_mul_of_nonneg_right hQsmall hL2pos.le)
    have hm := mul_le_mul_of_nonneg_left hL2upper (by positivity : 0 ≤ 1 / (100 * a))
    have hz := hh.trans hm
    convert hz using 1 <;> ring
  have hpoleeq : 27 / (8 * (σ - 1)) = (27 / 8 : Real) * (L / a) := by
    dsimp [σ, η]
    field_simp [ha.ne', hLpos.ne']
    <;> ring
  rw [hpoleeq] at hrep
  have hupper : 15 / (4 * g) ≤ ((27 / 8 : Real) + 6 / 100) * (L / a) := by
    have hh := hrep.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hE1upper (by norm_num))) hE2upper)
    convert hh using 1 <;> ring
  have hinv := one_div_lt_one_div_of_lt hg hgupper
  have hlower : (375 / 101 : Real) * (L / a) < 15 / (4 * g) := by
    have hh := mul_lt_mul_of_pos_left hinv (by norm_num : (0 : Real) < 15 / 4)
    convert hh using 1 <;> field_simp [ha.ne', hLpos.ne'] <;> ring
  have hnumeric : ((27 / 8 : Real) + 6 / 100) * (L / a) < (375 / 101 : Real) * (L / a) :=
    mul_lt_mul_of_pos_right (by norm_num) (div_pos hLpos ha)
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTArbitraryDisk -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


theorem exists_taoPNT_zero_free_disks_any_parameter (d : Real) (hd : 0 < d) :
    ∃ U₀ : Real, ∀ t : Real, U₀ ≤ taoLogFrequency t →
      let L := Real.log (taoPNTFrequency t)
      let δ := d / L
      let α := 1 + δ / 100
      let R := 4 * δ
      0 < δ ∧ R ≤ 1 ∧ 1 < α ∧ α + R ≤ 2 ∧
      ∀ w ∈ ball ((α : Complex) + (t : Complex) * Complex.I) R,
        taoZetaPoleRemoved w ≠ 0 := by
  obtain ⟨Uz, hzero⟩ := exists_riemannZeta_zero_free_region_any_coefficient (1000 * d) (by positivity)
  let U₀ := max (Uz + 2) (max 4 (Real.exp (max 1 (1000 * d))))
  refine ⟨U₀, ?_⟩
  intro t ht
  let U := taoLogFrequency t
  let P := taoPNTFrequency t
  let L := Real.log P
  let δ := d / L
  let α := 1 + δ / 100
  let R := 4 * δ
  have hUz : Uz + 2 ≤ U := (le_max_left _ _).trans ht
  have hU4 : 4 ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hUexp : Real.exp (max 1 (1000 * d)) ≤ U :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hUpos : 0 < U := by linarith
  have hUP : U + 1 ≤ P := by
    have habs : |t| = 2 * Real.pi * U := by dsimp [U, taoLogFrequency]; field_simp
    dsimp [P, taoPNTFrequency]
    rw [habs]
    nlinarith only [hU4, Real.pi_gt_three]
  have hlogU : max 1 (1000 * d) ≤ Real.log U := by
    have hh := Real.log_le_log (Real.exp_pos _) hUexp
    simpa only [Real.log_exp] using hh
  have hlogUP : Real.log U ≤ L := Real.log_le_log hUpos (by linarith only [hUP])
  have hL1 : 1 ≤ L := (le_max_left _ _).trans (hlogU.trans hlogUP)
  have hdL : 1000 * d ≤ L := (le_max_right _ _).trans (hlogU.trans hlogUP)
  have hLpos : 0 < L := by linarith only [hL1]
  have hδpos : 0 < δ := div_pos hd hLpos
  have hδsmall : δ ≤ 1 / 1000 := by
    apply (div_le_iff₀ hLpos).mpr
    linarith only [hdL]
  have hR1 : R ≤ 1 := by dsimp [R]; linarith only [hδsmall]
  have hα : 1 < α := by dsimp [α]; linarith only [hδpos]
  have hright : α + R ≤ 2 := by dsimp [α, R]; linarith only [hδsmall]
  refine ⟨hδpos, hR1, hα, hright, ?_⟩
  intro w hw
  have hdist := mem_ball.mp hw
  have hfreq := abs_taoLogFrequency_sub_le_dist_imaginary_centers w α t
  have hfreq1 : |taoLogFrequency w.im - U| < 1 := hfreq.trans_lt (hdist.trans_le hR1)
  obtain ⟨hflow, hfhigh⟩ := abs_lt.mp hfreq1
  have hwUz : Uz ≤ taoLogFrequency w.im := by linarith only [hflow, hUz]
  have hwU1 : 1 < taoLogFrequency w.im := by linarith only [hflow, hU4]
  have hwlogpos : 0 < Real.log (taoLogFrequency w.im) := Real.log_pos hwU1
  have hwlogle : Real.log (taoLogFrequency w.im) ≤ L :=
    Real.log_le_log (by linarith only [hwU1]) (by linarith only [hfhigh, hUP])
  have hreDist := abs_re_sub_le_dist w ((α : Complex) + (t : Complex) * Complex.I)
  have hcre : (((α : Complex) + (t : Complex) * Complex.I)).re = α := by simp
  rw [hcre] at hreDist
  have hre := (abs_lt.mp (hreDist.trans_lt hdist)).1
  have hwre : 1 - (399 / 100 : Real) * δ < w.re := by
    dsimp [α, R] at hre
    linarith only [hre]
  have hfrac : (399 / 100 : Real) * δ ≤ (1000 * d) / Real.log (taoLogFrequency w.im) := by
    have hmono := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1000 * d) hwlogpos hwlogle
    have hleft : (399 / 100 : Real) * δ ≤ (1000 * d) / L := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hLpos.le
      linarith only [hd]
    exact hleft.trans hmono
  have hz := hzero w.im w.re hwUz (by linarith only [hwre, hfrac])
  apply taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero
  right
  simpa only [Complex.re_add_im] using hz

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTArbitraryLogDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Set Topology


theorem exists_taoPNT_logDerivative_log_sq_any_parameter (d : Real) (hd : 0 < d) :
    ∃ C U₀ : Real, 0 < C ∧ ∀ t : Real, U₀ ≤ taoLogFrequency t →
      let L := Real.log (taoPNTFrequency t)
      let δ := d / L
      ∀ γ : Real, 1 - δ ≤ γ → γ ≤ 1 + δ →
        taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
        ‖logDeriv taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2 := by
  obtain ⟨Ug, hgeom⟩ := exists_taoPNT_zero_free_disks_any_parameter d hd
  obtain ⟨Un, hnear⟩ := exists_taoNearbyFrequencyThreshold
  obtain ⟨Us, hscale⟩ := exists_taoPNT_delta_zeroFreeBaseRadius_threshold d hd.le
  obtain ⟨Ul, hlog⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  let U₀ := max Ug (max Un (max Us (max Ul 4)))
  let C := 6 * taoPNTBorelConstant d / d
  have hB : 0 < taoPNTBorelConstant d := by
    unfold taoPNTBorelConstant
    positivity
  have hC : 0 < C := div_pos (mul_pos (by norm_num) hB) hd
  refine ⟨C, U₀, hC, ?_⟩
  intro t ht
  let U := taoLogFrequency t
  let P := taoPNTFrequency t
  let L := Real.log P
  let δ := d / L
  let α := 1 + δ / 100
  let R := 4 * δ
  have hUg : Ug ≤ U := (le_max_left _ _).trans ht
  have hUn : Un ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hUs : Us ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have hUl : Ul ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))
  have hU4 : 4 ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))
  have hlogU : 1 ≤ Real.log U := hlog U hUl
  have hUpos : 0 < U := by linarith only [hU4]
  have hPpos : 0 < P := (taoPNTFrequency_gt_one t).trans' zero_lt_one
  have habs : |t| = 2 * Real.pi * U := by dsimp [U, taoLogFrequency]; field_simp
  have hP : P = 3 + 2 * Real.pi * U := by dsimp [P, taoPNTFrequency]; rw [habs]
  have hUP : U ≤ P := by rw [hP]; nlinarith only [hU4, Real.pi_gt_three]
  have hL1 : 1 ≤ L := hlogU.trans (Real.log_le_log hUpos hUP)
  have hLpos : 0 < L := by linarith only [hL1]
  obtain ⟨hδ, hR1, hα, hright, hHnz⟩ := hgeom t hUg
  have hsc : (399 / 100 : Real) * δ ≤ taoZeroFreeBaseRadius U / 4 := by
    have hs := hscale U hUs
    dsimp [δ, L]
    rw [hP]
    exact hs
  have hleft : 1 - taoZeroFreeBaseRadius U / 4 ≤ α - R := by
    dsimp [α, R]
    linarith only [hsc]
  have hRpos : 0 < R := by dsimp [R]; positivity
  change ∀ γ : Real, 1 - δ ≤ γ → γ ≤ 1 + δ →
    taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
    ‖logDeriv taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2
  intro γ hlow hhigh
  have htarget : ((γ : Complex) + (t : Complex) * Complex.I) ∈
      ball ((α : Complex) + (t : Complex) * Complex.I) (R / 3) := by
    rw [mem_ball, Complex.dist_eq]
    have heq : ((γ : Complex) + (t : Complex) * Complex.I) -
        ((α : Complex) + (t : Complex) * Complex.I) = ((γ - α : Real) : Complex) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    dsimp [α, R]
    constructor <;> linarith only [hlow, hhigh, hδ]
  have hraw := norm_logDeriv_taoZetaPoleRemoved_le_high_disk
    (t := t) (α := α) (R := R) (U := U)
    (z := ((γ : Complex) + (t : Complex) * Complex.I))
    rfl hU4 hlogU hRpos hR1 hα hleft hright (fun V hV => hnear U V hUn hV) hHnz htarget
  have hnum := taoPNT_borel_numerator_le hd hUpos hPpos hlogU hUP hL1
  have hraw' : ‖logDeriv taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤
      24 * (taoPNTBorelConstant d * L) / R := by
    apply hraw.trans
    apply div_le_div_of_nonneg_right _ hRpos.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [α, δ, L, add_sub_cancel_left] using hnum
  refine ⟨hHnz _ ((ball_subset_ball (by linarith : R / 3 ≤ R)) htarget), ?_⟩
  have heq : 24 * (taoPNTBorelConstant d * L) / R = C * L ^ 2 := by
    dsimp [R, δ, C]
    field_simp [hd.ne', hLpos.ne']
    <;> ring
  rwa [heq] at hraw'

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTArbitraryStrip -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoPNT_global_strip_any_parameter (d : Real) (hd : 0 < d) :
    ∃ C H₀ : Real, 0 < C ∧ 1 ≤ H₀ ∧ ∀ H t γ : Real, H₀ ≤ H → |t| ≤ H →
      let L := Real.log (3 + H)
      let δ := d / L
      0 < δ ∧ δ ≤ 1 / 2 ∧
      (1 - δ ≤ γ → γ ≤ 1 + δ →
        taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
        ‖logDeriv taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2) := by
  obtain ⟨Ch, U₀, hCh, hhigh⟩ := exists_taoPNT_logDerivative_log_sq_any_parameter d hd
  let A := max U₀ 0
  obtain ⟨e, K, he, hehalf, _hK, hlow⟩ :=
    exists_taoPNT_low_frequency_poleRemoved_bound A (le_max_right _ _)
  let C := max Ch K
  let B := max 1 (d / e)
  let H₀ := Real.exp B
  have hC : 0 < C := hCh.trans_le (le_max_left _ _)
  have hH₀ : 1 ≤ H₀ := Real.one_le_exp (by dsimp [B]; linarith [le_max_left 1 (d / e)])
  refine ⟨C, H₀, hC, hH₀, ?_⟩
  intro H t γ hH ht
  let L := Real.log (3 + H)
  let δ := d / L
  have hHone : 1 ≤ H := hH₀.trans hH
  have hB : B ≤ L := by
    have harg : Real.exp B ≤ 3 + H := by linarith only [hH]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos B) harg
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hB
  have hLpos : 0 < L := by linarith only [hL1]
  have hδ : 0 < δ := div_pos hd hLpos
  have hδe : δ ≤ e := by
    apply (div_le_iff₀ hLpos).mpr
    have hde : d / e ≤ L := (le_max_right _ _).trans hB
    have hm := (div_le_iff₀ he).mp hde
    linarith only [hm]
  refine ⟨hδ, hδe.trans hehalf, ?_⟩
  intro hγlo hγhi
  by_cases hfreq : U₀ ≤ taoLogFrequency t
  · let Lt := Real.log (taoPNTFrequency t)
    have hPt : 0 < taoPNTFrequency t := (taoPNTFrequency_gt_one t).trans' zero_lt_one
    have hLt : 0 < Lt := Real.log_pos (taoPNTFrequency_gt_one t)
    have hLtL : Lt ≤ L := by
      apply Real.log_le_log hPt
      dsimp [taoPNTFrequency]
      linarith only [ht]
    have hδt : δ ≤ d / Lt := div_le_div_of_nonneg_left hd.le hLt hLtL
    obtain ⟨hnz, hb⟩ := hhigh t hfreq γ (by linarith only [hγlo, hδt])
      (by linarith only [hγhi, hδt])
    have hsq : Lt ^ 2 ≤ L ^ 2 := by nlinarith only [hLt, hLtL]
    have hfactor := mul_le_mul (le_max_left Ch K) hsq (sq_nonneg Lt) hC.le
    exact ⟨hnz, hb.trans hfactor⟩
  · have hfreqA : taoLogFrequency t ≤ A := (le_of_not_ge hfreq).trans (le_max_left _ _)
    obtain ⟨hnz, hb⟩ := hlow t γ hfreqA (by linarith only [hγlo, hδe])
      (by linarith only [hγhi, hδe])
    have hsq : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hCmul : C ≤ C * L ^ 2 := by nlinarith only [hsq, hC]
    exact ⟨hnz, hb.trans ((le_max_right Ch K).trans hCmul)⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronArbitraryParameter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

theorem exists_taoVonMangoldtRieszSum_two_term_error_any_parameter (d : Real) (hd : 0 < d) :
    ∃ D H₀ : Real, 0 < D ∧ 1 ≤ H₀ ∧ ∀ H x : Real, H₀ ≤ H → 1 ≤ x →
      let L := Real.log (3 + H)
      ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤
        D * L ^ 2 * (x ^ (1 - d / L) + x ^ (1 + d / L) / H) := by
  obtain ⟨C, H₁, hC, hH₁, hstrip⟩ := exists_taoPNT_global_strip_any_parameter d hd
  let H₀ := max H₁ (Real.exp 1)
  refine ⟨taoPerronScalarConstant d C, H₀, taoPerronScalarConstant_pos hd hC.le,
    hH₁.trans (le_max_left _ _), ?_⟩
  intro H x hH hx
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hHone : 1 ≤ H := hH₁.trans hH1
  have hHpos : 0 < H := by linarith
  have hL : 1 ≤ Real.log (3 + H) := by
    have hh : Real.exp 1 ≤ 3 + H := by linarith [(le_max_right H₁ (Real.exp 1)).trans hH]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hh
  obtain ⟨hδ, hhalf, _⟩ := hstrip H 0 1 hH1 (by simpa using hHpos.le)
  have hraw := taoVonMangoldtRieszSum_error_of_strip hδ (show d / Real.log (3 + H) < 1 by linarith)
    hC.le hHpos hx (fun t u ht hu0 hu1 => (hstrip H t u hH1 ht).2.2 hu0 hu1)
  exact hraw.trans (taoPerronErrorBudget_simplified hd hC.le hL hHone
    (by linarith : 0 < x) hhalf)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronUnitHeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoPerron_unit_height_power_bounds {q : Real} (hq : 1 ≤ q) :
    let H := Real.exp (32 * q)
    let L := Real.log (3 + H)
    (Real.exp (q ^ 2)) ^ (1 - 512 / L) ≤ Real.exp (q ^ 2) * Real.exp (-8 * q) ∧
    (Real.exp (q ^ 2)) ^ (1 + 512 / L) / H ≤ Real.exp (q ^ 2) * Real.exp (-8 * q) := by
  let H := Real.exp (32 * q)
  let L := Real.log (3 + H)
  change (Real.exp (q ^ 2)) ^ (1 - 512 / L) ≤ Real.exp (q ^ 2) * Real.exp (-8 * q) ∧
    (Real.exp (q ^ 2)) ^ (1 + 512 / L) / H ≤ Real.exp (q ^ 2) * Real.exp (-8 * q)
  have hlogs := taoPerron_height_log_bounds (d := 31) (by norm_num) hq
  norm_num only [show (31 : Real) + 1 = 32 by norm_num, show (31 : Real) + 4 = 35 by norm_num] at hlogs
  have hlow : 32 * q ≤ L := hlogs.1
  have hhigh : L ≤ 35 * q := hlogs.2
  have hqpos : 0 < q := by linarith only [hq]
  have hLpos : 0 < L := by linarith only [hlow, hq]
  have hleft : 8 * q ≤ 512 * q ^ 2 / L := by
    apply (le_div_iff₀ hLpos).mpr
    have hm := mul_le_mul_of_nonneg_left hhigh (show 0 ≤ 8 * q by positivity)
    nlinarith only [hm, sq_nonneg q]
  have hright : 512 * q ^ 2 / L ≤ 16 * q := by
    apply (div_le_iff₀ hLpos).mpr
    have hm := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 16 * q by positivity)
    nlinarith only [hm]
  constructor
  · rw [← Real.exp_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show q ^ 2 * (1 - 512 / L) = q ^ 2 - 512 * q ^ 2 / L by ring]
    linarith only [hleft]
  · change (Real.exp (q ^ 2)) ^ (1 + 512 / L) / Real.exp (32 * q) ≤ _
    rw [← Real.exp_mul, ← Real.exp_sub, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show q ^ 2 * (1 + 512 / L) = q ^ 2 + 512 * q ^ 2 / L by ring]
    linarith only [hright, hqpos]

theorem exists_taoVonMangoldtRieszSum_four_exp_sq_error :
    ∃ A Q₀ : Real, 0 < A ∧ 1 ≤ Q₀ ∧ ∀ q : Real, Q₀ ≤ q →
      ‖taoVonMangoldtRieszSum (Real.exp (q ^ 2)) - (Real.exp (q ^ 2) : Complex) / 2‖ ≤
        A * Real.exp (q ^ 2) * Real.exp (-4 * q) := by
  obtain ⟨D, H₀, hD, hH₀, herr⟩ :=
    exists_taoVonMangoldtRieszSum_two_term_error_any_parameter 512 (by norm_num)
  let A := (1225 / 4 : Real) * D
  let Q₀ := max 1 (Real.log H₀)
  refine ⟨A, Q₀, by positivity, le_max_left _ _, ?_⟩
  intro q hq
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
  have hq0 : 0 ≤ q := by linarith only [hq1]
  let H := Real.exp (32 * q)
  let L := Real.log (3 + H)
  have hH : H₀ ≤ H := by
    have hh : Real.log H₀ ≤ 32 * q := by linarith [(le_max_right 1 (Real.log H₀)).trans hq]
    simpa only [Real.exp_log (show 0 < H₀ by linarith)] using Real.exp_le_exp.mpr hh
  have hraw := herr H (Real.exp (q ^ 2)) hH (Real.one_le_exp (sq_nonneg q))
  have hlogs := taoPerron_height_log_bounds (d := 31) (by norm_num) hq1
  norm_num only [show (31 : Real) + 1 = 32 by norm_num, show (31 : Real) + 4 = 35 by norm_num] at hlogs
  have hL0 : 0 ≤ L := by linarith only [hlogs.1, hq1]
  have hLs : L ^ 2 ≤ 1225 * q ^ 2 := by
    have hh := mul_self_le_mul_self hL0 hlogs.2
    nlinarith only [hh]
  obtain ⟨hp1, hp2⟩ := taoPerron_unit_height_power_bounds hq1
  have hsum : (Real.exp (q ^ 2)) ^ (1 - 512 / L) + (Real.exp (q ^ 2)) ^ (1 + 512 / L) / H ≤
      2 * Real.exp (q ^ 2) * Real.exp (-8 * q) := by
    have hh := add_le_add hp1 hp2
    simpa only [two_mul, add_mul] using hh
  have habsorb := tao_sq_mul_exp_decay_le (b := 8) (by norm_num) hq0
  norm_num only [show (8 : Real) ^ 2 = 64 by norm_num, show (8 : Real) / 64 = 1 / 8 by norm_num,
    show (8 : Real) / 2 = 4 by norm_num] at habsorb
  calc
    _ ≤ D * L ^ 2 * ((Real.exp (q ^ 2)) ^ (1 - 512 / L) +
        (Real.exp (q ^ 2)) ^ (1 + 512 / L) / H) := hraw
    _ ≤ D * (1225 * q ^ 2) * (2 * Real.exp (q ^ 2) * Real.exp (-8 * q)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLs hD.le) hsum (by positivity) (by positivity)
    _ = (2450 * D) * Real.exp (q ^ 2) * (q ^ 2 * Real.exp (-8 * q)) := by ring
    _ ≤ (2450 * D) * Real.exp (q ^ 2) * ((1 / 8) * Real.exp (-4 * q)) :=
      mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = _ := by dsimp [A]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoRieszUnitRootLog -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

theorem exists_taoVonMangoldtRieszSum_four_root_log_error :
    ∃ A X₀ : Real, 0 < A ∧ 1 ≤ X₀ ∧ ∀ x : Real, X₀ ≤ x →
      ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤
        A * x * Real.exp (-4 * Real.sqrt (Real.log x)) := by
  obtain ⟨A, Q₀, hA, hQ, herr⟩ := exists_taoVonMangoldtRieszSum_four_exp_sq_error
  let X₀ := Real.exp (Q₀ ^ 2)
  refine ⟨A, X₀, hA, Real.one_le_exp (sq_nonneg Q₀), ?_⟩
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : Q₀ ^ 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Q₀ ^ 2)) hx
  have hlog0 : 0 ≤ Real.log x := (sq_nonneg Q₀).trans hlog
  have hq : Q₀ ≤ Real.sqrt (Real.log x) := by
    have hh := Real.sqrt_le_sqrt hlog
    simpa only [Real.sqrt_sq (show 0 ≤ Q₀ by linarith)] using hh
  have hex : Real.exp ((Real.sqrt (Real.log x)) ^ 2) = x := by
    rw [Real.sq_sqrt hlog0, Real.exp_log hx0]
  simpa only [hex] using herr (Real.sqrt (Real.log x)) hq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPsiUnitError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoPsi_unit_root_log_error :
    ∃ A X₀ : Real, 0 < A ∧ 1 ≤ X₀ ∧ ∀ x : Real, X₀ ≤ x →
      |Chebyshev.psi x - x| ≤ A * x * Real.exp (-Real.sqrt (Real.log x)) := by
  obtain ⟨A, X₀, hA, hX, herr⟩ := exists_taoVonMangoldtRieszSum_four_root_log_error
  let a : Real := 4
  have ha : 0 < a := by norm_num [a]
  let X₁ := max (2 * X₀) (max 4 (Real.exp ((4 * Real.log 2 / a) ^ 2)))
  have hX₁ : 1 ≤ X₁ := by
    have hh := le_max_left (2 * X₀) (max 4 (Real.exp ((4 * Real.log 2 / a) ^ 2)))
    dsimp [X₁]
    linarith
  refine ⟨1 + 8 * A, X₁, by positivity, hX₁, ?_⟩
  intro x hx
  have hXx : 2 * X₀ ≤ x := (le_max_left _ _).trans hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxexp : Real.exp ((4 * Real.log 2 / a) ^ 2) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := by linarith
  let e := Real.exp (-(a / 4) * Real.sqrt (Real.log x))
  let h := x * e
  let E := 4 * A * x ^ 2 * Real.exp (-(a / 2) * Real.sqrt (Real.log x))
  have he0 : 0 < e := Real.exp_pos _
  have hehalf : e ≤ 1 / 2 := tao_unsmoothing_step_decay ha hxexp
  have hh0 : 0 < h := mul_pos hx0 he0
  have hhhalf : h ≤ x / 2 := by
    have hh := mul_le_mul_of_nonneg_left hehalf hx0.le
    dsimp [h]
    linarith
  have hneighborhood {y : Real} (hylow : x / 2 ≤ y) (hyhigh : y ≤ 2 * x) :
      |taoVonMangoldtIntegrated y - y ^ 2 / 2| ≤ E :=
    taoVonMangoldtIntegrated_neighborhood_error ha hA.le hX herr hx4 hXx hylow hyhigh
  have hminus := hneighborhood (y := x - h) (by linarith) (by linarith)
  have hcenter := hneighborhood (y := x) (by linarith) (by linarith)
  have hplus := hneighborhood (y := x + h) (by linarith) (by linarith)
  have hpsi := taoPsi_error_of_three_integrated_errors hh0
    (show 0 < x - h by linarith) hminus hcenter hplus
  have heq : Real.exp (-(a / 2) * Real.sqrt (Real.log x)) = e ^ 2 := by
    dsimp [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbudget : (h ^ 2 / 2 + 2 * E) / h ≤ (1 + 8 * A) * x * e := by
    apply (div_le_iff₀ hh0).mpr
    dsimp [E, h]
    rw [heq]
    nlinarith only [sq_nonneg (x * e)]
  simpa only [e, a, show (4 : Real) / 4 = 1 by norm_num, neg_one_mul] using hpsi.trans hbudget

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecThetaDecayMajorant -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecThetaDecayMajorant (a t : Real) : Real :=
  t * iwaniecRootLogDecay a t * iwaniecMertensThetaKernel t

theorem iwaniec_exp_one_range {x : Real} (hx : Real.exp 1 ≤ x) : 1 < x ∧ 1 ≤ Real.log x := by
  constructor
  · exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : Real) < 1)).trans_le hx
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx

theorem iwaniecThetaDecayMajorant_nonneg (a : Real) {t : Real} (ht : 1 < t) :
    0 ≤ iwaniecThetaDecayMajorant a t := by
  have ht0 : 0 ≤ t := by linarith
  exact mul_nonneg (mul_nonneg ht0 (iwaniecRootLogDecay_pos a t).le) (iwaniecMertensThetaKernel_pos ht).le

theorem iwaniecThetaDecayMajorant_measurable (a : Real) : Measurable (iwaniecThetaDecayMajorant a) := by
  unfold iwaniecThetaDecayMajorant iwaniecRootLogDecay iwaniecMertensThetaKernel
  fun_prop

theorem iwaniecThetaDecayMajorant_pointwise (a : Real) {t : Real} (ht : Real.exp 1 ≤ t) :
    iwaniecThetaDecayMajorant a t ≤ 2 * iwaniecRootLogDensity a t := by
  obtain ⟨ht1, hL⟩ := iwaniec_exp_one_range ht
  have ht0 : 0 < t := by linarith
  have hL0 := Real.log_pos ht1
  have hv0 := Real.sqrt_pos.mpr hL0
  have hv1 : 1 ≤ Real.sqrt (Real.log t) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hvL : Real.sqrt (Real.log t) ≤ Real.log t := by
    nlinarith [Real.sq_sqrt hL0.le, sq_nonneg (Real.sqrt (Real.log t) - 1)]
  have hscalar : (1 + Real.log t) / (Real.log t) ^ 2 ≤ 2 / Real.sqrt (Real.log t) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hL0) hv0).mpr
    have h1 := mul_le_mul_of_nonneg_right (show 1 + Real.log t ≤ 2 * Real.log t by linarith) hv0.le
    have h2 := mul_le_mul_of_nonneg_left hvL (show 0 ≤ 2 * Real.log t by positivity)
    nlinarith
  calc
    _ = (iwaniecRootLogDecay a t / t) * ((1 + Real.log t) / (Real.log t) ^ 2) := by
      unfold iwaniecThetaDecayMajorant iwaniecMertensThetaKernel
      field_simp [ht0.ne']
    _ ≤ (iwaniecRootLogDecay a t / t) * (2 / Real.sqrt (Real.log t)) :=
      mul_le_mul_of_nonneg_left hscalar (div_nonneg (iwaniecRootLogDecay_pos a t).le ht0.le)
    _ = _ := by unfold iwaniecRootLogDensity; ring

theorem iwaniecThetaDecayMajorant_integrable {a x : Real} (ha : 0 < a) (hx : Real.exp 1 ≤ x) :
    IntegrableOn (iwaniecThetaDecayMajorant a) (Set.Ioi x) := by
  have hi := (iwaniecRootLogDensity_integrable ha (iwaniec_exp_one_range hx).1).const_mul 2
  apply hi.mono' (iwaniecThetaDecayMajorant_measurable a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htExp : Real.exp 1 ≤ t := hx.trans ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg (iwaniecThetaDecayMajorant_nonneg a (iwaniec_exp_one_range htExp).1)]
  exact iwaniecThetaDecayMajorant_pointwise a htExp

/-- The actual theta-to-Mertens kernel has a rate-preserving tail bound:
the coefficient a in the exponential remains exactly a. -/
theorem iwaniecThetaDecayMajorant_integral_bound {a x : Real} (ha : 0 < a) (hx : Real.exp 1 ≤ x) :
    (∫ t in Set.Ioi x, iwaniecThetaDecayMajorant a t) ≤ (4 / a) * iwaniecRootLogDecay a x := by
  have hi := iwaniecThetaDecayMajorant_integrable ha hx
  have hj := (iwaniecRootLogDensity_integrable ha (iwaniec_exp_one_range hx).1).const_mul 2
  have h := MeasureTheory.integral_mono_ae hi hj (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact iwaniecThetaDecayMajorant_pointwise a (hx.trans ht.le))
  rw [MeasureTheory.integral_const_mul, iwaniecRootLogDensity_integral ha (iwaniec_exp_one_range hx).1] at h
  convert h using 1 <;> ring

theorem iwaniecThetaDecayMajorant_finite_bound {a x y : Real} (ha : 0 < a) (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, iwaniecThetaDecayMajorant a t) ≤ (4 / a) * iwaniecRootLogDecay a x := by
  have hi := iwaniecThetaDecayMajorant_integrable ha hx
  rw [intervalIntegral.integral_of_le hxy]
  apply (setIntegral_mono_set hi _ _).trans (iwaniecThetaDecayMajorant_integral_bound ha hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact iwaniecThetaDecayMajorant_nonneg a ((iwaniec_exp_one_range hx).1.trans ht)
  · exact Filter.Eventually.of_forall (fun t ht => ht.1)

theorem iwaniecThetaDecayMajorant_intervalIntegrable {a x y : Real} (ha : 0 < a) (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (iwaniecThetaDecayMajorant a) volume x y := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
  exact (iwaniecThetaDecayMajorant_integrable ha hx).mono_set Set.Ioc_subset_Ioi_self

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensThetaAbel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecMertensThetaKernel_intervalIntegrable {a b : Real} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable iwaniecMertensThetaKernel volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact iwaniecMertensThetaKernel_continuousOn.mono (fun x hx => (lt_min ha hb).trans_le hx.1)

theorem iwaniecLogKernel_deriv_integrableOn {x : Real} (hx : 2 ≤ x) :
    IntegrableOn (deriv iwaniecLogKernel) (Set.Icc (2 : Real) x) := by
  have hc : ContinuousOn (fun t => -iwaniecMertensThetaKernel t) (Set.Icc (2 : Real) x) :=
    (iwaniecMertensThetaKernel_continuousOn.mono (fun t ht => by change 1 < t; linarith [ht.1])).neg
  apply hc.integrableOn_Icc.congr_fun _ measurableSet_Icc
  intro t ht
  exact (iwaniecLogKernel_hasDerivAt (by linarith [ht.1] : 1 < t)).deriv.symm

theorem iwaniecTheta_weight_intervalIntegrable {a b : Real} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun t => Chebyshev.theta t * iwaniecMertensThetaKernel t) volume a b := by
  have hwi : IntegrableOn iwaniecMertensThetaKernel (Set.Icc a b) :=
    (iwaniecMertensThetaKernel_continuousOn.mono (fun t ht => by change 1 < t; linarith [ht.1])).integrableOn_Icc
  have h := integrableOn_mul_sum_Icc iwaniecThetaPrimeCoefficient (m := 0) (show 0 ≤ a by linarith) hwi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
  apply h.congr_fun _ measurableSet_Icc
  intro t _ht
  dsimp only
  rw [iwaniecThetaPrimeCoefficient_sum]
  ring

/-- Literal RS 1962 (4.18), on the actual real prime cutoff and theta.
The proof is the source Abel substitution f(t)=1/t. -/
theorem iwaniecPrimeReciprocalReal_theta_formula {x : Real} (hx : 2 ≤ x) :
    iwaniecPrimeReciprocalReal x = Chebyshev.theta x / (x * Real.log x) +
      ∫ t in (2 : Real)..x, Chebyshev.theta t * iwaniecMertensThetaKernel t := by
  have h := sum_mul_eq_sub_integral_mul₁ iwaniecThetaPrimeCoefficient
    iwaniecThetaPrimeCoefficient_zero iwaniecThetaPrimeCoefficient_one x
    (fun t ht => (iwaniecLogKernel_hasDerivAt (by linarith [ht.1] : 1 < t)).differentiableAt)
    (iwaniecLogKernel_deriv_integrableOn hx)
  rw [← iwaniecPrimeReciprocalReal_weighted_theta, iwaniecThetaPrimeCoefficient_sum] at h
  have hi : (∫ t in Set.Ioc (2 : Real) x, deriv iwaniecLogKernel t *
      ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, iwaniecThetaPrimeCoefficient n) =
      -(∫ t in (2 : Real)..x, Chebyshev.theta t * iwaniecMertensThetaKernel t) := by
    rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp only
    rw [(iwaniecLogKernel_hasDerivAt (by linarith [ht.1] : 1 < t)).deriv, iwaniecThetaPrimeCoefficient_sum]
    ring
  rw [hi] at h
  rw [h]
  unfold iwaniecLogKernel
  ring

theorem iwaniecPrimeReciprocalSum_theta_formula {N : Nat} (hN : 2 ≤ N) :
    Erdos696.Mertens.primeReciprocalSum N = Chebyshev.theta N / ((N : Real) * Real.log N) +
      ∫ t in (2 : Real)..(N : Real), Chebyshev.theta t * iwaniecMertensThetaKernel t := by
  have h := iwaniecPrimeReciprocalReal_theta_formula (x := (N : Real)) (by exact_mod_cast hN)
  simpa only [iwaniecPrimeReciprocalReal_nat] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensRealLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecMertensRealRemainder (x : Real) : Real :=
  iwaniecPrimeReciprocalReal x - Real.log (Real.log x) - Erdos696.Mertens.meisselMertensConstant

theorem iwaniecMertensRealRemainder_nat (N : Nat) :
    iwaniecMertensRealRemainder N = iwaniecPrimeReciprocalRemainder N := by
  simp only [iwaniecMertensRealRemainder, iwaniecPrimeReciprocalReal_nat, iwaniecPrimeReciprocalRemainder]

theorem iwaniec_tendsto_log_floor_difference :
    Tendsto (fun x : Real => Real.log (⌊x⌋₊ : Real) - Real.log x) atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : Real) ≠ 0)).tendsto.comp
    (tendsto_nat_floor_div_atTop (R := Real))
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : Real)] with x hx
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn0 : (0 : Real) < ⌊x⌋₊ := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  exact Real.log_div hn0.ne' (by linarith : x ≠ 0)

theorem iwaniec_tendsto_log_floor_ratio :
    Tendsto (fun x : Real => Real.log (⌊x⌋₊ : Real) / Real.log x) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : Real))).add
    (iwaniec_tendsto_log_floor_difference.div_atTop Real.tendsto_log_atTop)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with x hx
  field_simp [(Real.log_pos hx).ne']
  <;> ring

theorem iwaniec_tendsto_loglog_floor_difference :
    Tendsto (fun x : Real => Real.log (Real.log (⌊x⌋₊ : Real)) - Real.log (Real.log x)) atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : Real) ≠ 0)).tendsto.comp iwaniec_tendsto_log_floor_ratio
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : Real)] with x hx
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn1 : (1 : Real) < ⌊x⌋₊ := by exact_mod_cast (show 1 < ⌊x⌋₊ by omega)
  exact Real.log_div (Real.log_pos hn1).ne' (Real.log_pos (show 1 < x by linarith)).ne'

/-- The actual natural-cutoff Mertens fixedValue is transported to real x;
the floor and logarithmic correction are proved, not silently reindexed. -/
theorem tendsto_iwaniecMertensRealRemainder : Tendsto iwaniecMertensRealRemainder atTop (nhds 0) := by
  have h := (tendsto_iwaniecPrimeReciprocalRemainder_zero.comp (tendsto_nat_floor_atTop (α := Real))).add
    iwaniec_tendsto_loglog_floor_difference
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards with x
  unfold iwaniecMertensRealRemainder iwaniecPrimeReciprocalRemainder iwaniecPrimeReciprocalReal
  simp only [Function.comp_apply]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensThetaNormalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecMertensThetaBoundary (x : Real) : Real :=
  (Chebyshev.theta x - x) / (x * Real.log x)

def iwaniecMertensThetaErrorDensity (x : Real) : Real :=
  (Chebyshev.theta x - x) * iwaniecMertensThetaKernel x

def iwaniecMertensThetaBase : Real := 1 / Real.log 2 - Real.log (Real.log 2)

theorem iwaniecMertensTheta_baseline_hasDerivAt {x : Real} (hx : 1 < x) :
    HasDerivAt (fun t : Real => Real.log (Real.log t) - 1 / Real.log t)
      (x * iwaniecMertensThetaKernel x) x := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hlog := Real.hasDerivAt_log hx0.ne'
  have h := (hlog.log hl.ne').sub ((hasDerivAt_const x (1 : Real)).div hlog hl.ne')
  apply h.congr_deriv
  unfold iwaniecMertensThetaKernel
  field_simp [hx0.ne', hl.ne']
  <;> ring

theorem iwaniecMertensTheta_baseline_intervalIntegrable {a b : Real} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t => t * iwaniecMertensThetaKernel t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_id.mul (iwaniecMertensThetaKernel_continuousOn.mono (fun x hx => (lt_min ha hb).trans_le hx.1))

theorem iwaniecMertensThetaErrorDensity_intervalIntegrable {a b : Real} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable iwaniecMertensThetaErrorDensity volume a b := by
  have hi := (iwaniecTheta_weight_intervalIntegrable ha hb).sub
    (iwaniecMertensTheta_baseline_intervalIntegrable (by linarith : 1 < a) (by linarith : 1 < b))
  have hEq : (fun t : Real => Chebyshev.theta t * iwaniecMertensThetaKernel t - t * iwaniecMertensThetaKernel t) =
      iwaniecMertensThetaErrorDensity := by
    funext t
    unfold iwaniecMertensThetaErrorDensity
    ring
  rwa [hEq] at hi

theorem iwaniecMertensTheta_baseline_integral {x : Real} (hx : 2 ≤ x) :
    (∫ t in (2 : Real)..x, t * iwaniecMertensThetaKernel t) =
      Real.log (Real.log x) - 1 / Real.log x + iwaniecMertensThetaBase := by
  have hi := iwaniecMertensTheta_baseline_intervalIntegrable (by norm_num : (1 : Real) < 2) (by linarith : 1 < x)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
    rw [Set.uIcc_of_le hx] at ht
    exact iwaniecMertensTheta_baseline_hasDerivAt (by linarith [ht.1] : 1 < t)) hi
  rw [h]
  unfold iwaniecMertensThetaBase
  ring

/-- Finite, exactly normalized precursor to RS (4.20), retaining the
actual previously constructed Meissel-Mertens fixedValue. -/
theorem iwaniecMertensRealRemainder_theta_finite {x : Real} (hx : 2 ≤ x) :
    iwaniecMertensRealRemainder x = iwaniecMertensThetaBoundary x + iwaniecMertensThetaBase -
      Erdos696.Mertens.meisselMertensConstant + ∫ t in (2 : Real)..x, iwaniecMertensThetaErrorDensity t := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  have hsplit : Chebyshev.theta x / (x * Real.log x) = iwaniecMertensThetaBoundary x + 1 / Real.log x := by
    unfold iwaniecMertensThetaBoundary
    field_simp [hx0.ne', hl.ne']
    <;> ring
  have hfun : (fun t : Real => Chebyshev.theta t * iwaniecMertensThetaKernel t) =
      (fun t : Real => iwaniecMertensThetaErrorDensity t + t * iwaniecMertensThetaKernel t) := by
    funext t
    unfold iwaniecMertensThetaErrorDensity
    ring
  unfold iwaniecMertensRealRemainder
  rw [iwaniecPrimeReciprocalReal_theta_formula hx, hsplit, hfun,
    intervalIntegral.integral_add (iwaniecMertensThetaErrorDensity_intervalIntegrable le_rfl hx)
      (iwaniecMertensTheta_baseline_intervalIntegrable (by norm_num : (1 : Real) < 2) (by linarith : 1 < x)),
    iwaniecMertensTheta_baseline_integral hx]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensThetaBoundaryLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecTheta_error_coarse {x : Real} (hx : 0 ≤ x) :
    |Chebyshev.theta x - x| ≤ (Real.log 4 + 1) * x := by
  have h := abs_add_le (Chebyshev.theta x) (-x)
  rw [abs_of_nonneg (Chebyshev.theta_nonneg x), abs_neg, abs_of_nonneg hx, ← sub_eq_add_neg] at h
  have htheta := Chebyshev.theta_le_log4_mul_x hx
  nlinarith

theorem iwaniecMertensThetaBoundary_abs_bound {x : Real} (hx : 1 < x) :
    |iwaniecMertensThetaBoundary x| ≤ (Real.log 4 + 1) / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  unfold iwaniecMertensThetaBoundary
  rw [abs_div, abs_of_pos (mul_pos hx0 hl)]
  calc
    _ ≤ ((Real.log 4 + 1) * x) / (x * Real.log x) :=
      div_le_div_of_nonneg_right (iwaniecTheta_error_coarse hx0.le) (mul_pos hx0 hl).le
    _ = _ := by field_simp

/-- Only the elementary Chebyshev bound is needed to remove this
endpoint in the fixedValue-identification limit. No PNT error rate is assumed. -/
theorem tendsto_iwaniecMertensThetaBoundary : Tendsto iwaniecMertensThetaBoundary atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := fun x : Real => (Real.log 4 + 1) / Real.log x) _
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1 : Real)] with x hx
  simpa only [Real.norm_eq_abs] using iwaniecMertensThetaBoundary_abs_bound hx

theorem tendsto_iwaniecMertensThetaErrorDensity_primitive :
    Tendsto (fun x : Real => ∫ t in (2 : Real)..x, iwaniecMertensThetaErrorDensity t) atTop
      (nhds (Erdos696.Mertens.meisselMertensConstant - iwaniecMertensThetaBase)) := by
  have h := ((tendsto_iwaniecMertensRealRemainder.sub tendsto_iwaniecMertensThetaBoundary).sub_const
    iwaniecMertensThetaBase).add_const Erdos696.Mertens.meisselMertensConstant
  simp only [sub_self, zero_sub] at h
  have he : -iwaniecMertensThetaBase + Erdos696.Mertens.meisselMertensConstant =
      Erdos696.Mertens.meisselMertensConstant - iwaniecMertensThetaBase := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : Real)] with x hx
  rw [iwaniecMertensRealRemainder_theta_finite hx]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensThetaTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The actual theta-error improper tail exists and has its fully
identified value. This does not assert absolute integrability or a rate. -/
theorem iwaniecMertensTheta_tail_limit {x : Real} (hx : 2 ≤ x) :
    Tendsto (fun y : Real => ∫ t in x..y, iwaniecMertensThetaErrorDensity t) atTop
      (nhds (iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x)) := by
  have h := tendsto_iwaniecMertensThetaErrorDensity_primitive.sub_const
    (∫ t in (2 : Real)..x, iwaniecMertensThetaErrorDensity t)
  have he : (Erdos696.Mertens.meisselMertensConstant - iwaniecMertensThetaBase) -
      (∫ t in (2 : Real)..x, iwaniecMertensThetaErrorDensity t) =
      iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x := by
    rw [iwaniecMertensRealRemainder_theta_finite hx]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop x] with y hy
  exact intervalIntegral.integral_interval_sub_left
    (iwaniecMertensThetaErrorDensity_intervalIntegrable le_rfl (hx.trans hy))
    (iwaniecMertensThetaErrorDensity_intervalIntegrable le_rfl hx)

/-- The original natural-cutoff Mertens remainder, not a redefined
fixedValue or error interface, is the endpoint term minus the actual tail. -/
theorem iwaniecPrimeReciprocalRemainder_theta_tail {N : Nat} (hN : 2 ≤ N) :
    Tendsto (fun y : Real =>
      (Chebyshev.theta N - (N : Real)) / ((N : Real) * Real.log N) -
        ∫ t in (N : Real)..y, (Chebyshev.theta t - t) * (1 + Real.log t) / (t ^ 2 * Real.log t ^ 2))
      atTop (nhds (iwaniecPrimeReciprocalRemainder N)) := by
  have h := (tendsto_const_nhds (x := iwaniecMertensThetaBoundary (N : Real))).sub
    (iwaniecMertensTheta_tail_limit (x := (N : Real)) (by exact_mod_cast hN))
  rw [sub_sub_cancel, iwaniecMertensRealRemainder_nat] at h
  apply h.congr'
  filter_upwards with y
  unfold iwaniecMertensThetaBoundary
  congr 1
  apply intervalIntegral.integral_congr
  intro t _ht
  unfold iwaniecMertensThetaErrorDensity iwaniecMertensThetaKernel
  ring

/-- Literal RS 1962 (4.20), with the source improper integral expressed
by its defining cutoff limit and the lower tail endpoint x retained. -/
theorem iwaniecMertens_RS420_improper {x : Real} (hx : 2 ≤ x) :
    Tendsto (fun y : Real => Real.log (Real.log x) + Erdos696.Mertens.meisselMertensConstant +
      (Chebyshev.theta x - x) / (x * Real.log x) -
      ∫ t in x..y, (Chebyshev.theta t - t) * (1 + Real.log t) / (t ^ 2 * Real.log t ^ 2))
      atTop (nhds (iwaniecPrimeReciprocalReal x)) := by
  have h := (tendsto_const_nhds (x := Real.log (Real.log x) + Erdos696.Mertens.meisselMertensConstant +
    iwaniecMertensThetaBoundary x)).sub (iwaniecMertensTheta_tail_limit hx)
  have he : Real.log (Real.log x) + Erdos696.Mertens.meisselMertensConstant + iwaniecMertensThetaBoundary x -
      (iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x) = iwaniecPrimeReciprocalReal x := by
    unfold iwaniecMertensRealRemainder
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards with y
  unfold iwaniecMertensThetaBoundary
  congr 1
  apply intervalIntegral.integral_congr
  intro t _ht
  unfold iwaniecMertensThetaErrorDensity iwaniecMertensThetaKernel
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensRateTransfer -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecMertensThetaErrorDensity_envelope {a A x t : Real}
    (hx : Real.exp 1 ≤ x) (ht : x ≤ t)
    (hθ : |Chebyshev.theta t - t| ≤ A * t * iwaniecRootLogDecay a t) :
    |iwaniecMertensThetaErrorDensity t| ≤ A * iwaniecThetaDecayMajorant a t := by
  have ht1 := (iwaniec_exp_one_range (hx.trans ht)).1
  unfold iwaniecMertensThetaErrorDensity
  rw [abs_mul, abs_of_pos (iwaniecMertensThetaKernel_pos ht1)]
  calc
    _ ≤ (A * t * iwaniecRootLogDecay a t) * iwaniecMertensThetaKernel t :=
      mul_le_mul_of_nonneg_right hθ (iwaniecMertensThetaKernel_pos ht1).le
    _ = _ := by unfold iwaniecThetaDecayMajorant; ring

theorem iwaniecMertensTheta_finite_tail_envelope {a A x y : Real} (ha : 0 < a) (hA : 0 ≤ A)
    (hx : Real.exp 1 ≤ x) (hxy : x ≤ y)
    (hθ : ∀ t ≥ x, |Chebyshev.theta t - t| ≤ A * t * iwaniecRootLogDecay a t) :
    |∫ t in x..y, iwaniecMertensThetaErrorDensity t| ≤ (4 / a) * A * iwaniecRootLogDecay a x := by
  have hi := (iwaniecThetaDecayMajorant_intervalIntegrable ha hx hxy).const_mul A
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := iwaniecMertensThetaErrorDensity) (g := fun t => A * iwaniecThetaDecayMajorant a t) hxy (by
      filter_upwards with t ht
      simpa only [Real.norm_eq_abs] using iwaniecMertensThetaErrorDensity_envelope hx ht.1.le (hθ t ht.1.le)) hi
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
  calc
    _ ≤ A * ∫ t in x..y, iwaniecThetaDecayMajorant a t := h
    _ ≤ A * ((4 / a) * iwaniecRootLogDecay a x) :=
      mul_le_mul_of_nonneg_left (iwaniecThetaDecayMajorant_finite_bound ha hx hxy) hA
    _ = _ := by ring

theorem iwaniecMertensThetaBoundary_envelope {a A x : Real} (hA : 0 ≤ A) (hx : Real.exp 1 ≤ x)
    (hθ : |Chebyshev.theta x - x| ≤ A * x * iwaniecRootLogDecay a x) :
    |iwaniecMertensThetaBoundary x| ≤ A * iwaniecRootLogDecay a x := by
  obtain ⟨hx1, hlog1⟩ := iwaniec_exp_one_range hx
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx1
  unfold iwaniecMertensThetaBoundary
  rw [abs_div, abs_of_pos (mul_pos hx0 hlog)]
  calc
    _ ≤ (A * x * iwaniecRootLogDecay a x) / (x * Real.log x) :=
      div_le_div_of_nonneg_right hθ (mul_pos hx0 hlog).le
    _ = (A * iwaniecRootLogDecay a x) / Real.log x := by field_simp
    _ ≤ _ := div_le_self (mul_nonneg hA (iwaniecRootLogDecay_pos a x).le) hlog1

/-- Rate-preserving transfer for the actual theta function and the
actual Mertens remainder. The theta envelope is an explicit hypothesis;
this theorem is not a producer of that still-unproved envelope. -/
theorem iwaniecMertensRealRemainder_bound_of_theta_envelope {a A x : Real} (ha : 0 < a) (hA : 0 ≤ A)
    (hx : Real.exp 1 ≤ x)
    (hθ : ∀ t ≥ x, |Chebyshev.theta t - t| ≤ A * t * iwaniecRootLogDecay a t) :
    |iwaniecMertensRealRemainder x| ≤ (1 + 4 / a) * A * iwaniecRootLogDecay a x := by
  have hx2 : 2 ≤ x := Real.exp_one_gt_two.le.trans hx
  have htail : |iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x| ≤
      (4 / a) * A * iwaniecRootLogDecay a x := by
    apply le_of_tendsto (by simpa only [Real.norm_eq_abs] using (iwaniecMertensTheta_tail_limit hx2).norm)
    filter_upwards [eventually_ge_atTop x] with y hy
    exact iwaniecMertensTheta_finite_tail_envelope ha hA hx hy hθ
  have hb := iwaniecMertensThetaBoundary_envelope hA hx (hθ x le_rfl)
  have htri := abs_add_le (iwaniecMertensThetaBoundary x)
    (-(iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x))
  rw [abs_neg, show iwaniecMertensThetaBoundary x + -(iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x) =
    iwaniecMertensRealRemainder x by ring] at htri
  calc
    _ ≤ |iwaniecMertensThetaBoundary x| + |iwaniecMertensThetaBoundary x - iwaniecMertensRealRemainder x| := htri
    _ ≤ A * iwaniecRootLogDecay a x + (4 / a) * A * iwaniecRootLogDecay a x := add_le_add hb htail
    _ = _ := by ring

theorem iwaniecPrimeReciprocalRemainder_bound_of_theta_envelope {a A : Real} {N : Nat}
    (ha : 0 < a) (hA : 0 ≤ A) (hN : Real.exp 1 ≤ (N : Real))
    (hθ : ∀ t ≥ (N : Real), |Chebyshev.theta t - t| ≤ A * t * Real.exp (-a * Real.sqrt (Real.log t))) :
    |iwaniecPrimeReciprocalRemainder N| ≤ (1 + 4 / a) * A * Real.exp (-a * Real.sqrt (Real.log (N : Real))) := by
  have h := iwaniecMertensRealRemainder_bound_of_theta_envelope ha hA hN hθ
  simpa only [iwaniecMertensRealRemainder_nat, iwaniecRootLogDecay] using h

theorem iwaniecPrimeReciprocalRemainder_unit_bound_of_theta_envelope {A : Real} {N : Nat}
    (hA : 0 ≤ A) (hN : Real.exp 1 ≤ (N : Real))
    (hθ : ∀ t ≥ (N : Real), |Chebyshev.theta t - t| ≤ A * t * Real.exp (-Real.sqrt (Real.log t))) :
    |iwaniecPrimeReciprocalRemainder N| ≤ 5 * A * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  have h := iwaniecPrimeReciprocalRemainder_bound_of_theta_envelope (a := 1) (by norm_num) hA hN (by simpa only [neg_one_mul] using hθ)
  simpa only [div_one, show (1 : Real) + 4 = 5 by norm_num, neg_one_mul] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoMertensUnitError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

theorem exists_taoTheta_unit_root_log_error :
    ∃ A X₀ : Real, 0 < A ∧ 1 ≤ X₀ ∧ ∀ x : Real, X₀ ≤ x →
      |Chebyshev.theta x - x| ≤ A * x * Real.exp (-Real.sqrt (Real.log x)) := by
  obtain ⟨A, X₀, hA, hX, herr⟩ := exists_taoPsi_unit_root_log_error
  let X₁ := max X₀ (Real.exp 16)
  refine ⟨A + 8, X₁, by positivity, hX.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp 16 ≤ x := (le_max_right _ _).trans hx
  have hpsi := herr x hxX
  have hpower : 2 * Real.sqrt x * Real.log x ≤ 8 * x * Real.exp (-Real.sqrt (Real.log x)) := by
    have hxexp' : Real.exp (((4 : Real) * 1) ^ 2) ≤ x := by
      simpa only [mul_one, show (4 : Real) ^ 2 = 16 by norm_num] using hxexp
    simpa only [neg_one_mul] using tao_prime_power_error_absorption (a := 1) (by norm_num) hxexp'
  have hpp := (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (hX.trans hxX)).trans hpower
  have htri := abs_add_le (Chebyshev.psi x - x) (-(Chebyshev.psi x - Chebyshev.theta x))
  rw [abs_neg, show Chebyshev.psi x - x + -(Chebyshev.psi x - Chebyshev.theta x) =
    Chebyshev.theta x - x by ring] at htri
  calc
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := htri
    _ ≤ A * x * Real.exp (-Real.sqrt (Real.log x)) + 8 * x * Real.exp (-Real.sqrt (Real.log x)) :=
      add_le_add hpsi hpp
    _ = _ := by ring

theorem exists_iwaniecMertensRealRemainder_unit_root_log_error :
    ∃ A X₀ : Real, 0 < A ∧ Real.exp 1 ≤ X₀ ∧ ∀ x : Real, X₀ ≤ x →
      |iwaniecMertensRealRemainder x| ≤ A * Real.exp (-Real.sqrt (Real.log x)) := by
  obtain ⟨A, X₀, hA, _hX, htheta⟩ := exists_taoTheta_unit_root_log_error
  let X₁ := max X₀ (Real.exp 1)
  refine ⟨5 * A, X₁, by positivity, le_max_right _ _, ?_⟩
  intro x hx
  have hxexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
  have ht : ∀ t ≥ x, |Chebyshev.theta t - t| ≤ A * t * iwaniecRootLogDecay 1 t := by
    intro t ht
    simpa only [iwaniecRootLogDecay, neg_one_mul] using htheta t (hxX.trans ht)
  have herr := iwaniecMertensRealRemainder_bound_of_theta_envelope (a := 1) (by norm_num) hA.le hxexp ht
  simpa only [iwaniecRootLogDecay, div_one, show (1 : Real) + 4 = 5 by norm_num, neg_one_mul] using herr

theorem exists_iwaniecPrimeReciprocalRemainder_unit_root_log_error :
    ∃ A : Real, ∃ N₀ : Nat, 0 < A ∧ 3 ≤ N₀ ∧ ∀ N : Nat, N₀ ≤ N →
      |iwaniecPrimeReciprocalRemainder N| ≤ A * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  obtain ⟨A, X₀, hA, _hX, herr⟩ := exists_iwaniecMertensRealRemainder_unit_root_log_error
  let N₀ := max 3 (Nat.ceil X₀)
  refine ⟨A, N₀, hA, le_max_left _ _, ?_⟩
  intro N hN
  have hXN : X₀ ≤ (N : Real) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right 3 (Nat.ceil X₀)).trans hN)
  simpa only [iwaniecMertensRealRemainder_nat] using herr (N : Real) hXN

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecEffectivePrimeRemainder -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem exists_iwaniecPrimeReciprocalRemainder_unit_error_all :
    ∃ C : Real, 0 < C ∧ ∀ N : Nat,
      |iwaniecPrimeReciprocalRemainder N| ≤ C * Real.exp (-Real.sqrt (Real.log (N : Real))) := by
  obtain ⟨A, N₀, hA, _hN₀, herr⟩ := exists_iwaniecPrimeReciprocalRemainder_unit_root_log_error
  let E : Nat → Real := fun n => |iwaniecPrimeReciprocalRemainder n| /
    Real.exp (-Real.sqrt (Real.log (n : Real)))
  let S : Real := ∑ n ∈ Finset.range N₀, E n
  let C : Real := A + 1 + S
  have hE : ∀ n, 0 ≤ E n := fun n => div_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ => hE n)
  have hC : 0 < C := by dsimp [C]; linarith
  have hAC : A ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro N
  by_cases hN : N₀ ≤ N
  · exact (herr N hN).trans (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  · have hNS : E N ≤ S := Finset.single_le_sum (fun n _ => hE n)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hN))
    have hNC : E N ≤ C := by dsimp [C]; linarith
    exact (div_le_iff₀ (Real.exp_pos _)).mp hNC

theorem iwaniec_sqrt_log_pred_gap {x : Real} (hx : 3 ≤ x) :
    Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log (x - 1)) + 1 := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < x - 1 := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogp : 0 ≤ Real.log (x - 1) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    linarith
  have hlog := Real.log_le_log hx0 (show x ≤ 2 * (x - 1) by linarith)
  rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hp0.ne'] at hlog
  have hsx := Real.sq_sqrt hlogx
  have hsp := Real.sq_sqrt hlogp
  have hpx := Real.sqrt_nonneg (Real.log x)
  have hpp := Real.sqrt_nonneg (Real.log (x - 1))
  nlinarith

theorem iwaniec_unit_decay_le_pred_envelope {x y : Real}
    (hx : 3 ≤ x) (hy : x - 1 ≤ y) :
    Real.exp (-Real.sqrt (Real.log y)) ≤
      Real.exp 1 * Real.exp (-Real.sqrt (Real.log x)) := by
  have hpred := iwaniec_sqrt_log_pred_gap hx
  have hlog := Real.log_le_log (by linarith : 0 < x - 1) hy
  have hsqrt := Real.sqrt_le_sqrt hlog
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecEulerTailBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology
open scoped BigOperators


def iwaniecEulerTailTerm (n : Nat) : Real :=
  if n.Prime then Real.log (1 / (1 - 1 / (n : Real))) - 1 / (n : Real) else 0

theorem iwaniecEulerTailTerm_nonneg (n : Nat) : 0 ≤ iwaniecEulerTailTerm n := by
  by_cases hn : n.Prime
  · have hp := Erdos696.Mertens.one_sub_inv_prime_pos n hn
    have hh := Real.log_le_sub_one_of_pos hp
    unfold iwaniecEulerTailTerm
    rw [if_pos hn, one_div, Real.log_inv]
    linarith only [hh]
  · simp [iwaniecEulerTailTerm, hn]

theorem iwaniecEulerTailTerm_le {n : Nat} (hn : 2 ≤ n) :
    iwaniecEulerTailTerm n ≤ 1 / ((n : Real) * ((n : Real) - 1)) := by
  have hn0 : (0 : Real) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n : Real) - 1 := by
    have h : (2 : Real) ≤ n := by exact_mod_cast hn
    linarith
  by_cases hp : n.Prime
  · have heq : 1 / (1 - 1 / (n : Real)) = 1 + 1 / ((n : Real) - 1) := by
      field_simp [hn0.ne', hn1.ne']
      <;> ring
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((n : Real) - 1) by positivity)
    unfold iwaniecEulerTailTerm
    rw [if_pos hp, heq]
    have hbound : Real.log (1 + 1 / ((n : Real) - 1)) - 1 / (n : Real) ≤
        1 / ((n : Real) - 1) - 1 / (n : Real) := by linarith only [hh]
    apply hbound.trans_eq
    field_simp [hn0.ne', hn1.ne']
    <;> ring
  · rw [iwaniecEulerTailTerm, if_neg hp]
    positivity

theorem iwaniecMertensTail_eq_sum (N : Nat) :
    Erdos696.Mertens.mertensTail N = ∑ n ∈ Finset.range (N + 1), iwaniecEulerTailTerm n := by
  unfold Erdos696.Mertens.mertensTail iwaniecEulerTailTerm
  rw [Finset.sum_filter]

theorem iwaniec_reciprocal_tail_interval {N M : Nat} (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∑ n ∈ Finset.Ico (N + 1) (M + 1), 1 / ((n : Real) * ((n : Real) - 1))) =
      1 / (N : Real) - 1 / (M : Real) := by
  have hN0 : (N : Real) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih]
      have hM : (0 : Real) < M := by exact_mod_cast (show 0 < M by omega)
      have hM1 : (M : Real) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp [hN0, hM.ne', hM1]
      <;> ring

theorem iwaniecMertensTail_interval_bound {N M : Nat} (hN : 1 ≤ N) (hNM : N ≤ M) :
    0 ≤ Erdos696.Mertens.mertensTail M - Erdos696.Mertens.mertensTail N ∧
      Erdos696.Mertens.mertensTail M - Erdos696.Mertens.mertensTail N ≤ 1 / (N : Real) := by
  have hsplit := Finset.sum_range_add_sum_Ico iwaniecEulerTailTerm (show N + 1 ≤ M + 1 by omega)
  have heq : Erdos696.Mertens.mertensTail M - Erdos696.Mertens.mertensTail N =
      ∑ n ∈ Finset.Ico (N + 1) (M + 1), iwaniecEulerTailTerm n := by
    rw [iwaniecMertensTail_eq_sum, iwaniecMertensTail_eq_sum]
    linarith only [hsplit]
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun n _ => iwaniecEulerTailTerm_nonneg n), ?_⟩
  have hsum : (∑ n ∈ Finset.Ico (N + 1) (M + 1), iwaniecEulerTailTerm n) ≤
      ∑ n ∈ Finset.Ico (N + 1) (M + 1), 1 / ((n : Real) * ((n : Real) - 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    exact iwaniecEulerTailTerm_le (by have hh := (Finset.mem_Ico.mp hn).1; omega)
  rw [iwaniec_reciprocal_tail_interval hN hNM] at hsum
  exact hsum.trans (sub_le_self _ (by positivity))

theorem iwaniecMertensTail_limit_bound {N : Nat} (hN : 1 ≤ N) :
    0 ≤ Erdos696.Mertens.mertensH' - Erdos696.Mertens.mertensTail N ∧
      |Erdos696.Mertens.mertensH' - Erdos696.Mertens.mertensTail N| ≤ 1 / (N : Real) := by
  have hlim := Erdos696.Mertens.mertensTail_tendsto.sub_const (Erdos696.Mertens.mertensTail N)
  have hnonneg : 0 ≤ Erdos696.Mertens.mertensH' - Erdos696.Mertens.mertensTail N := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (iwaniecMertensTail_interval_bound hN hM).1
  refine ⟨hnonneg, ?_⟩
  rw [abs_of_nonneg hnonneg]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (iwaniecMertensTail_interval_bound hN hM).2

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLogKernelDistortion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


def iwaniecLogKernelTwoStepRatio (k : Nat) : Real :=
  iwaniecLogKernel (k : Real) / iwaniecLogKernel (k + 2 : Nat)

theorem iwaniecLogKernelTwoStepRatio_eq
    {k : Nat} (hk : 2 ≤ k) :
    iwaniecLogKernelTwoStepRatio k =
      (((k : Real) + 2) / (k : Real)) *
        (Real.log ((k : Real) + 2) / Real.log (k : Real)) := by
  have hkPos : (0 : Real) < k := by exact_mod_cast (show 0 < k by omega)
  have hkTwoPos : (0 : Real) < (k : Real) + 2 := by positivity
  have hkLog : Real.log (k : Real) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hkPos (by norm_cast; omega)
  have hkTwoLog : Real.log ((k : Real) + 2) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hkTwoPos (by norm_cast; omega)
  unfold iwaniecLogKernelTwoStepRatio iwaniecLogKernel
  push_cast
  field_simp [hkPos.ne', hkLog, hkTwoLog]

theorem one_le_iwaniecLogKernelTwoStepRatio
    {k : Nat} (hk : 2 ≤ k) :
    1 ≤ iwaniecLogKernelTwoStepRatio k := by
  have hkKernelPos : 0 < iwaniecLogKernel (k + 2 : Nat) := by
    apply iwaniecLogKernel_pos
    norm_cast
    omega
  unfold iwaniecLogKernelTwoStepRatio
  rw [le_div_iff₀ hkKernelPos]
  have hanti := iwaniecLogKernel_antitoneOn_Ici_two
    (a := (k : Real)) (b := (k + 2 : Nat))
  simpa using hanti
    (show (2 : Real) ≤ (k : Real) by exact_mod_cast hk)
    (show (2 : Real) ≤ ((k + 2 : Nat) : Real) by
      exact_mod_cast (show 2 ≤ k + 2 by omega))
    (show (k : Real) ≤ ((k + 2 : Nat) : Real) by
      exact_mod_cast (show k ≤ k + 2 by omega))

theorem tendsto_log_nat_add_two_div_log_nat :
    Tendsto
      (fun k : Nat => Real.log ((k : Real) + 2) / Real.log (k : Real))
      atTop (nhds 1) := by
  have hdiff : Tendsto
      (fun k : Nat => Real.log ((k : Real) + 2) - Real.log (k : Real))
      atTop (nhds 0) :=
    (Real.tendsto_log_comp_add_sub_log 2).comp
      tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun k : Nat => Real.log (k : Real)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hquot : Tendsto
      (fun k : Nat =>
        (Real.log ((k : Real) + 2) - Real.log (k : Real)) /
          Real.log (k : Real)) atTop (nhds 0) :=
    hdiff.div_atTop hden
  have hone : Tendsto
      (fun k : Nat => 1 +
        (Real.log ((k : Real) + 2) - Real.log (k : Real)) /
          Real.log (k : Real)) atTop (nhds 1) := by
    convert (tendsto_const_nhds.add hquot) using 1 <;> norm_num
  apply hone.congr'
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hkPos : (0 : Real) < k := by exact_mod_cast (show 0 < k by omega)
  have hkLog : Real.log (k : Real) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hkPos (by norm_cast; omega)
  field_simp [hkLog]
  ring

theorem tendsto_nat_add_two_div_nat :
    Tendsto (fun k : Nat => ((k : Real) + 2) / (k : Real))
      atTop (nhds 1) := by
  have h := tendsto_add_mul_div_add_mul_atTop_nhds
    (2 : Real) 0 1 (d := (1 : Real)) one_ne_zero
  convert h using 1
  · funext k
    push_cast
    ring
  · norm_num

/-- Unit-interval distortion of the logarithmic kernel tends to one.  This
is the qualitative replacement for the paper's local `1 + O(1/n)` factor. -/
theorem tendsto_iwaniecLogKernelTwoStepRatio_one :
    Tendsto iwaniecLogKernelTwoStepRatio atTop (nhds 1) := by
  have hprod := tendsto_nat_add_two_div_nat.mul
    tendsto_log_nat_add_two_div_log_nat
  have heq :
      (fun k : Nat => ((k : Real) + 2) / (k : Real) *
        (Real.log ((k : Real) + 2) / Real.log (k : Real))) =ᶠ[atTop]
        iwaniecLogKernelTwoStepRatio := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact (iwaniecLogKernelTwoStepRatio_eq hk).symm
  simpa using hprod.congr' heq

theorem iwaniecLogLogIncrement_le_ratio_mul_next
    {n : Nat} (hn : 3 ≤ n) :
    iwaniecLogLogValue n - iwaniecLogLogValue (n - 1) ≤
      iwaniecLogKernelTwoStepRatio (n - 1) *
        (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) := by
  have hk : 2 ≤ n - 1 := by omega
  have hratioNonneg : 0 ≤ iwaniecLogKernelTwoStepRatio (n - 1) :=
    (one_le_iwaniecLogKernelTwoStepRatio hk).trans' zero_le_one
  have hnextKernelPos :
      iwaniecLogKernel ((n + 1 : Nat) : Real) ≠ 0 := by
    exact (iwaniecLogKernel_pos (by norm_cast; omega)).ne'
  have hratioKernel :
      iwaniecLogKernel ((n - 1 : Nat) : Real) =
        iwaniecLogKernelTwoStepRatio (n - 1) *
          iwaniecLogKernel ((n + 1 : Nat) : Real) := by
    unfold iwaniecLogKernelTwoStepRatio
    have hindex : n - 1 + 2 = n + 1 := by omega
    rw [hindex]
    exact (div_mul_cancel₀ _ hnextKernelPos).symm
  calc
    iwaniecLogLogValue n - iwaniecLogLogValue (n - 1) ≤
        iwaniecLogKernel ((n - 1 : Nat) : Real) :=
      logLogIncrement_le_iwaniecLogKernel_at_pred hn
    _ = iwaniecLogKernelTwoStepRatio (n - 1) *
        iwaniecLogKernel ((n + 1 : Nat) : Real) := hratioKernel
    _ ≤ iwaniecLogKernelTwoStepRatio (n - 1) *
        (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) := by
      apply mul_le_mul_of_nonneg_left
        (iwaniecLogKernel_at_nat_le_logLogIncrement
          (show 3 ≤ n + 1 by omega)) hratioNonneg

theorem iwaniecWeightedLogLogIncrement_le_ratio_mul_next
    (b : Nat → Real) {n : Nat} (hn : 3 ≤ n)
    (hbNonneg : 0 ≤ b n) (hbStep : b n ≤ b (n + 1)) :
    b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1)) ≤
      iwaniecLogKernelTwoStepRatio (n - 1) *
        (b (n + 1) *
          (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) := by
  have hincNonneg :
      0 ≤ iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n := by
    exact (iwaniecLogKernel_at_nat_le_logLogIncrement
      (show 3 ≤ n + 1 by omega)).trans' (iwaniecLogKernel_pos
        (show (1 : Real) < (n + 1 : Nat) by norm_cast; omega)).le
  have hratioNonneg : 0 ≤ iwaniecLogKernelTwoStepRatio (n - 1) :=
    (one_le_iwaniecLogKernelTwoStepRatio (by omega)).trans' zero_le_one
  calc
    b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1)) ≤
      b n * (iwaniecLogKernelTwoStepRatio (n - 1) *
        (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) := by
      exact mul_le_mul_of_nonneg_left
        (iwaniecLogLogIncrement_le_ratio_mul_next hn) hbNonneg
    _ = iwaniecLogKernelTwoStepRatio (n - 1) *
        (b n * (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) := by
      ring
    _ ≤ iwaniecLogKernelTwoStepRatio (n - 1) *
        (b (n + 1) *
          (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) := by
      apply mul_le_mul_of_nonneg_left _ hratioNonneg
      exact mul_le_mul_of_nonneg_right hbStep hincNonneg

theorem eventually_iwaniecLogKernelTwoStepRatio_le_one_add
    {delta : Real} (hdelta : 0 < delta) :
    ∀ᶠ k : Nat in atTop,
      iwaniecLogKernelTwoStepRatio k ≤ 1 + delta := by
  have hmetric := Metric.tendsto_atTop.mp
    tendsto_iwaniecLogKernelTwoStepRatio_one delta hdelta
  obtain ⟨K₀, hK₀⟩ := hmetric
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hdist := hK₀ k hk
  rw [Real.dist_eq] at hdist
  have hupper := (le_abs_self
    (iwaniecLogKernelTwoStepRatio k - 1)).trans hdist.le
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecWeightedLogIncrementShift -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem sum_Icc_succ_shift
    (f : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    ∑ n ∈ Finset.Icc B A, f (n + 1) =
      ∑ m ∈ Finset.Icc (B + 1) (A + 1), f m := by
  apply Finset.sum_bij (fun n _hn => n + 1)
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨m - 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro n hn
    rfl

/-- Aggregate adjacent-interval distortion for a nonnegative increasing
weight.  Every factor and endpoint is finite and literal. -/
theorem iwaniecLogLogIncrementWeightedInterval_le_shift
    (b : Nat → Real) {B A : Nat} {rho : Real}
    (hB : 3 ≤ B) (hBA : B ≤ A) (hrho : 0 ≤ rho)
    (hbNonneg : ∀ n ∈ Finset.Icc B (A + 1), 0 ≤ b n)
    (hbIncreasing : ∀ n ∈ Finset.Icc B A, b n ≤ b (n + 1))
    (hratio : ∀ k : Nat, B - 1 ≤ k →
      iwaniecLogKernelTwoStepRatio k ≤ rho) :
    iwaniecLogLogIncrementWeightedInterval b B A ≤
      rho * iwaniecLogLogIncrementWeightedInterval b (B + 1) (A + 1) := by
  unfold iwaniecLogLogIncrementWeightedInterval
  calc
    (∑ n ∈ Finset.Icc B A,
        b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1))) ≤
      ∑ n ∈ Finset.Icc B A,
        rho * (b (n + 1) *
          (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnData := Finset.mem_Icc.mp hn
      have hpoint := iwaniecWeightedLogLogIncrement_le_ratio_mul_next b
        (hB.trans hnData.1)
        (hbNonneg n (Finset.mem_Icc.mpr ⟨hnData.1, hnData.2.trans (Nat.le_succ A)⟩))
        (hbIncreasing n hn)
      have hnextNonneg :
          0 ≤ b (n + 1) *
            (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) := by
        apply mul_nonneg
        · apply hbNonneg (n + 1)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hkernel := iwaniecLogKernel_at_nat_le_logLogIncrement
              (show 3 ≤ n + 1 by omega)
          exact (iwaniecLogKernel_pos (by norm_cast; omega)).le.trans hkernel
      exact hpoint.trans (mul_le_mul_of_nonneg_right
        (hratio (n - 1) (by omega)) hnextNonneg)
    _ = rho * ∑ n ∈ Finset.Icc B A,
        b (n + 1) *
          (iwaniecLogLogValue (n + 1) - iwaniecLogLogValue n) := by
      rw [Finset.mul_sum]
    _ = rho * ∑ m ∈ Finset.Icc (B + 1) (A + 1),
        b m * (iwaniecLogLogValue m - iwaniecLogLogValue (m - 1)) := by
      apply congrArg (fun value : Real => rho * value)
      have hshift := sum_Icc_succ_shift
        (fun m => b m *
          (iwaniecLogLogValue m - iwaniecLogLogValue (m - 1))) hBA
      simpa using hshift

/-- Uniform `1 + delta` aggregate distortion once the lower endpoint is
large. -/
theorem eventually_iwaniecLogLogIncrementWeightedInterval_le_shift
    {delta : Real} (hdelta : 0 < delta) :
    ∃ B₀ : Nat, ∀ B A : Nat, ∀ b : Nat → Real,
      B₀ ≤ B → B ≤ A →
      (∀ n ∈ Finset.Icc B (A + 1), 0 ≤ b n) →
      (∀ n ∈ Finset.Icc B A, b n ≤ b (n + 1)) →
      iwaniecLogLogIncrementWeightedInterval b B A ≤
        (1 + delta) *
          iwaniecLogLogIncrementWeightedInterval b (B + 1) (A + 1) := by
  have hratioEvent :=
    eventually_iwaniecLogKernelTwoStepRatio_le_one_add hdelta
  rw [eventually_atTop] at hratioEvent
  obtain ⟨K₀, hK₀⟩ := hratioEvent
  refine ⟨max 3 (K₀ + 1), ?_⟩
  intro B A b hB hBA hbNonneg hbIncreasing
  apply iwaniecLogLogIncrementWeightedInterval_le_shift b
    (le_trans (Nat.le_max_left 3 (K₀ + 1)) hB) hBA
    (by linarith) hbNonneg hbIncreasing
  intro k hk
  apply hK₀
  omega

end

end Erdos1212Kernel
end
