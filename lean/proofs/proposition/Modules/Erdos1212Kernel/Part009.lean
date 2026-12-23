import Erdos1212Kernel.Part008
import Mathlib

/- Erdos1212Kernel.Analytic.MertensZeta -/
section
/- Adapted for Lean 4.35 from Jayyhk/erdos-lean, Apache-2.0,
   32434b3a0859bb1e485fa7e530f38eee73a3debf, problems/696/Erdos696.lean.
   Mertens portion used by Alex Chengyu Li's proof of Erdos 1212,
   crabsatellite/erdos-1212-visible-lattice-path at
   400001f0847afe36a26c588d34445210dbdc116e. -/

namespace Erdos696.Mertens
open scoped BigOperators Topology
open Nat Real Finset Filter MeasureTheory ArithmeticFunction
noncomputable section

/-- The mertensH' value from the main file, restated here for convenience. -/
def mertensH_val : ℝ := ∑' (p : Nat.Primes), (Real.log (1 / (1 - 1 / (p : ℝ))) - 1 / (p : ℝ))

/-! ### Step 1: The limit of ζ(σ)(σ-1) as σ → 1+ -/

/-
For real σ > 1, the Riemann zeta function equals 1/(σ-1) + γ + O(σ-1).
In particular, (σ-1)·ζ(σ) → 1 and ζ(σ) - 1/(σ-1) → γ.
-/
lemma zeta_near_one_real :
    Filter.Tendsto (fun σ : ℝ => (riemannZeta (σ : ℂ)).re - 1 / (σ - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 Real.eulerMascheroniConstant) := by
  have h_zeta : Filter.Tendsto (fun s : ℂ => riemannZeta s - 1 / (s - 1)) (nhdsWithin 1 {1}ᶜ) (nhds (Complex.ofReal (Real.eulerMascheroniConstant))) := by
    convert tendsto_riemannZeta_sub_one_div using 1;
  have := h_zeta.comp ( show Filter.Tendsto ( fun σ : ℝ => ↑σ ) ( nhdsWithin 1 ( Set.Ioi 1 ) ) ( nhdsWithin 1 { 1 } ᶜ ) from ?_ );
  · convert Complex.continuous_re.continuousAt.tendsto.comp this using 2 ; norm_num;
    norm_num [ Complex.normSq, sq ];
  · refine' Filter.Tendsto.inf _ _ <;> norm_num;
    · exact Complex.continuous_ofReal.tendsto 1;
    · exact fun x hx => ne_of_gt hx

/-! ### Step 2: Log ζ(σ) = -log(σ-1) + O(σ-1) -/

/-
As σ → 1+ (real), log(ζ(σ)) + log(σ-1) → 0.
-/
lemma log_zeta_plus_log_sigma_minus_one :
    Filter.Tendsto (fun σ : ℝ => Real.log ((riemannZeta (σ : ℂ)).re) + Real.log (σ - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
  -- Use the fact that $(σ-1)ζ(σ) → 1$ as $σ → 1+$.
  have h_prod : Filter.Tendsto (fun σ : ℝ => (σ - 1) * (riemannZeta (σ : ℂ)).re) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have h_zeta_approx : Filter.Tendsto (fun σ : ℝ => (σ - 1) * ((riemannZeta (σ : ℂ)).re - 1 / (σ - 1))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have a : Tendsto (fun σ : ℝ => σ - 1) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (1-1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.sub continuousAt_const)
      simpa using! a.mul zeta_near_one_real
    have := h_zeta_approx.const_add 1;
    simpa using this.congr' ( by filter_upwards [ self_mem_nhdsWithin ] with x hx using by rw [ mul_sub, mul_div_cancel₀ _ ( sub_ne_zero_of_ne hx.out.ne' ) ] ; ring );
  convert Filter.Tendsto.congr' _ ( Filter.Tendsto.log h_prod _ ) using 1 <;> norm_num;
  filter_upwards [ h_prod.eventually ( lt_mem_nhds one_pos ) ] with x hx using by rw [ Real.log_mul ( by aesop ) ( by aesop ) ] ; ring;

/-
For real σ > 1, log ζ(σ) = ∑_p [-log(1 - p^{-σ})].
-/
lemma log_zeta_eq_sum_primes (σ : ℝ) (hσ : 1 < σ) :
    Real.log ((riemannZeta (σ : ℂ)).re) =
      ∑' (p : Nat.Primes), (-Real.log (1 - (p : ℝ) ^ (-σ))) := by
  -- From riemannZeta_eulerProduct_exp_log (Mathlib): exp(∑' p, -log(1 - p^{-s})) = ζ(s) for Re(s) > 1.
  have h_exp_sum : Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) = (riemannZeta (σ : ℂ)).re := by
    have h : (Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ)^(-σ))) : ℂ) =
        riemannZeta (σ : ℂ) := by
      rw [← riemannZeta_eulerProduct_exp_log (show 1 < (σ : ℂ).re by simpa),
        Complex.ofReal_exp, Complex.ofReal_tsum]
      congr 1
      apply tsum_congr
      intro p
      have hp : (1:ℝ) < p := Nat.one_lt_cast.mpr p.2.one_lt
      have hle : (p:ℝ)^(-σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp.le (by linarith)
      rw [Complex.ofReal_neg, Complex.ofReal_log (sub_nonneg.mpr hle),
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
        Complex.ofReal_neg, Complex.ofReal_natCast]
    simpa only [Complex.ofReal_re] using congrArg Complex.re h
  rw [ ← h_exp_sum, Real.log_exp ]

/-! ### Step 4: Decompose log ζ(σ) = P(σ) + H(σ) -/

/-- The "prime zeta function" P(σ) = ∑_p p^{-σ}. -/
def primeZetaReal (σ : ℝ) : ℝ := ∑' (p : Nat.Primes), (p : ℝ) ^ (-σ)

/-- The "tail" H(σ) = ∑_p ∑_{k≥2} p^{-kσ}/k. -/
def mertensH_sigma (σ : ℝ) : ℝ :=
  ∑' (p : Nat.Primes), ((-Real.log (1 - (p : ℝ) ^ (-σ))) - (p : ℝ) ^ (-σ))

/-
H(σ) → mertensH_val as σ → 1+.
-/
lemma mertensH_sigma_tendsto :
    Filter.Tendsto mertensH_sigma (nhdsWithin 1 (Set.Ioi 1)) (𝓝 mertensH_val) := by
  refine' ( tendsto_tsum_of_dominated_convergence _ _ _ );
  refine' fun p => ( p : ℝ ) ⁻¹ ^ 2 * 2;
  · exact Summable.mul_right _ <| by simpa using! Summable.subtype (Real.summable_one_div_nat_pow.2 one_lt_two) _
  · intro p
    have hp : (1:ℝ) < p := Nat.one_lt_cast.mpr p.2.one_lt
    have powlim : Tendsto (fun σ : ℝ => (p:ℝ)^(-σ)) (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (p:ℝ)⁻¹) := by
      rw [← Real.rpow_neg_one]
      apply Tendsto.rpow tendsto_const_nhds
      · exact tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.neg)
      · exact Or.inl (by linarith)
    have nz : 1 - (p:ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp).ne'
    simpa only [one_div, Real.log_inv] using!
      (((tendsto_const_nhds.sub powlim).log nz).neg.sub powlim)
  · -- For any prime $p$, we have $|-\log(1 - p^{-\sigma}) - p^{-\sigma}| \leq \frac{p^{-2\sigma}}{1 - p^{-\sigma}}$.
    have h_bound : ∀ p : Nat.Primes, ∀ σ : ℝ, 1 ≤ σ → |-(Real.log (1 - (p : ℝ) ^ (-σ))) - (p : ℝ) ^ (-σ)| ≤ (p : ℝ) ^ (-2 * σ) / (1 - (p : ℝ) ^ (-σ)) := by
      intros p σ hσ
      have h_log_bound : ∀ x : ℝ, 0 < x ∧ x < 1 → |-(Real.log (1 - x)) - x| ≤ x^2 / (1 - x) := by
        intro x hx; rw [ abs_le ] ; constructor <;> nlinarith [ Real.log_inv ( 1 - x ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by linarith : 0 < 1 - x ) ), Real.log_le_sub_one_of_pos ( by linarith : 0 < 1 - x ), mul_inv_cancel₀ ( by linarith : ( 1 - x ) ≠ 0 ), div_mul_cancel₀ ( x ^ 2 ) ( by linarith : ( 1 - x ) ≠ 0 ) ] ;
      convert h_log_bound ( ( p : ℝ ) ^ ( -σ ) ) ⟨ Real.rpow_pos_of_pos ( Nat.cast_pos.mpr p.prop.pos ) _, by simpa using Real.rpow_lt_rpow_of_exponent_lt ( Nat.one_lt_cast.mpr p.prop.one_lt ) ( neg_lt_zero.mpr ( by positivity ) ) ⟩ using 1 ; ring;
      rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( Nat.cast_nonneg _ ) ] ; ring;
    -- For any prime $p$, we have $|-\log(1 - p^{-\sigma}) - p^{-\sigma}| \leq \frac{p^{-2\sigma}}{1 - p^{-\sigma}} \leq \frac{p^{-2}}{1 - p^{-1}}$.
    have h_bound_simplified : ∀ p : Nat.Primes, ∀ σ : ℝ, 1 ≤ σ → |-(Real.log (1 - (p : ℝ) ^ (-σ))) - (p : ℝ) ^ (-σ)| ≤ (p : ℝ) ^ (-2 : ℝ) / (1 - (p : ℝ) ^ (-1 : ℝ)) := by
      intros p σ hσ
      specialize h_bound p σ hσ
      have h_bound_simplified : (p : ℝ) ^ (-2 * σ) / (1 - (p : ℝ) ^ (-σ)) ≤ (p : ℝ) ^ (-2 : ℝ) / (1 - (p : ℝ) ^ (-1 : ℝ)) := by
        gcongr <;> norm_num;
        · exact lt_of_lt_of_le ( Real.rpow_lt_rpow_of_exponent_lt ( mod_cast p.2.one_lt ) ( show ( -1 : ℝ ) < 0 by norm_num ) ) ( by norm_num );
        · exact_mod_cast p.2.one_lt.le;
        · linarith;
        · exact_mod_cast p.2.one_lt.le;
      exact h_bound.trans h_bound_simplified;
    -- For any prime $p$, we have $\frac{p^{-2}}{1 - p^{-1}} \leq \frac{1}{p^2} \cdot 2$.
    have h_bound_final : ∀ p : Nat.Primes, (p : ℝ) ^ (-2 : ℝ) / (1 - (p : ℝ) ^ (-1 : ℝ)) ≤ (p : ℝ) ^ (-2 : ℝ) * 2 := by
      norm_cast ; norm_num;
      exact fun p => by rw [ div_eq_mul_inv ] ; exact mul_le_mul_of_nonneg_left ( by rw [ inv_eq_one_div, div_le_iff₀ ] <;> nlinarith [ show ( p : ℝ ) ≥ 2 by exact_mod_cast p.2.two_le, inv_mul_cancel₀ ( show ( p : ℝ ) ≠ 0 by exact_mod_cast p.2.ne_zero ) ] ) ( by positivity ) ;
    filter_upwards [ self_mem_nhdsWithin ] with σ hσ using fun p => le_trans ( h_bound_simplified p σ hσ.out.le ) ( le_trans ( h_bound_final p ) ( by norm_cast; norm_num ) )

/-
P(σ) + log(σ-1) → -mertensH_val as σ → 1+.
-/
lemma primeZeta_plus_log_tendsto :
    Filter.Tendsto (fun σ : ℝ => primeZetaReal σ + Real.log (σ - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (-mertensH_val)) := by
  have h_decomp : ∀ σ : ℝ, 1 < σ → primeZetaReal σ + Real.log (σ - 1) = (Real.log ((riemannZeta (σ : ℂ)).re) + Real.log (σ - 1)) - mertensH_sigma σ := by
    intro σ hσ
    have h_sum : ∑' (p : Nat.Primes), (-Real.log (1 - (p : ℝ) ^ (-σ))) = ∑' (p : Nat.Primes), (p : ℝ) ^ (-σ) + ∑' (p : Nat.Primes), ((-Real.log (1 - (p : ℝ) ^ (-σ))) - (p : ℝ) ^ (-σ)) := by
      rw [ ← Summable.tsum_add ] ; congr ; ext p ; ring;
      · exact Summable.subtype ( Real.summable_nat_rpow.2 <| by linarith ) _;
      · -- We'll use the fact that if the series $\sum_{p} p^{-\sigma}$ converges, then the series $\sum_{p} (-\log(1 - p^{-\sigma}) - p^{-\sigma})$ also converges.
        have h_summable : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ)) := by
          exact Summable.subtype ( Real.summable_nat_rpow.2 <| by linarith ) _;
        refine' .of_nonneg_of_le ( fun p => _ ) ( fun p => _ ) ( h_summable.mul_left 2 );
        · linarith [ Real.log_le_sub_one_of_pos ( show 0 < 1 - ( p : ℝ ) ^ ( -σ ) by exact sub_pos.mpr ( by simpa using Real.rpow_lt_rpow_of_exponent_lt ( Nat.one_lt_cast.mpr p.prop.one_lt ) ( neg_lt_zero.mpr ( by positivity ) ) ) ) ];
        · have h_log_bound : ∀ x : ℝ, 0 < x ∧ x ≤ 1 / 2 → -Real.log (1 - x) ≤ 2 * x := by
            exact fun x hx => by nlinarith [ Real.log_inv ( 1 - x ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by linarith : 0 < 1 - x ) ), mul_inv_cancel₀ ( by linarith : ( 1 - x ) ≠ 0 ) ] ;
          have h_log_bound : 0 < (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
            norm_num [ Real.rpow_neg ];
            exact ⟨ Real.rpow_pos_of_pos ( Nat.cast_pos.mpr p.prop.pos ) _, by rw [ inv_eq_one_div, div_le_div_iff₀ ] <;> first | positivity | nlinarith [ show ( p : ℝ ) ≥ 2 by exact_mod_cast p.prop.two_le, show ( p : ℝ ) ^ σ ≥ p by exact le_trans ( by norm_num ) ( Real.rpow_le_rpow_of_exponent_le ( Nat.one_le_cast.mpr p.prop.pos ) hσ.le ) ] ⟩;
          linarith [ ‹∀ x : ℝ, 0 < x ∧ x ≤ 1 / 2 → -Real.log ( 1 - x ) ≤ 2 * x› _ h_log_bound ];
    linarith! [ log_zeta_eq_sum_primes σ hσ ];
  rw [ Filter.tendsto_congr' ( Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => by rw [ h_decomp x hx ] ) ] ; convert ( log_zeta_plus_log_sigma_minus_one.sub mertensH_sigma_tendsto ) using 1 ; ring;

/-! ### Step 5: Abel summation + Abelian theorem -/

/-
Abel summation for the prime zeta function: discrete version.
For ε > 0: ∑_p (1/p)·p^{-ε} = ∑_{n≥2} A(n)·(n^{-ε} - (n+1)^{-ε}) where A(n) = ∑_{p≤n} 1/p.
-/
lemma abel_summation_primeZeta (ε : ℝ) (hε : 0 < ε) :
    primeZetaReal (1 + ε) =
      ∑' n : ℕ, (if n ≥ 2 then
        (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, 1 / (p : ℝ)) *
        ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))
      else 0) := by
  -- By definition of primeZetaReal, we have primeZetaReal (1 + ε) = ∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε)).
  have h_primeZetaReal : primeZetaReal (1 + ε) = ∑' p : Nat.Primes, (1 / (p : ℝ)) * (p : ℝ) ^ (-ε) := by
    unfold primeZetaReal;
    norm_num [ Real.rpow_add, Real.rpow_neg, mul_comm ];
    exact tsum_congr fun p => by rw [ Real.rpow_add ( Nat.cast_pos.mpr p.2.pos ), Real.rpow_neg ( Nat.cast_nonneg _ ), Real.rpow_neg_one ] ; ring;
  have h_abel_summation : ∀ N : ℕ, ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 / (p : ℝ)) * (p : ℝ) ^ (-ε) = (∑ n ∈ Finset.Icc 2 N, (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (1 / (p : ℝ))) * ((n : ℝ) ^ (-ε) - (n + 1 : ℝ) ^ (-ε))) + (∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 / (p : ℝ))) * (N + 1 : ℝ) ^ (-ε) := by
    intro N; induction' N with N ih <;> norm_num [ Finset.sum_range_succ, Finset.sum_filter ] at *;
    rcases N with ( _ | N ) <;> simp_all +decide [ Finset.sum_Ioc_succ_top, (Nat.succ_eq_succ ▸ Finset.Icc_succ_left_eq_Ioc) ];
    norm_num [ Finset.sum_range_succ ] ; ring;
    grind;
  -- Let's choose any $N$ and look at the expression.
  have h_limit : Filter.Tendsto (fun N : ℕ => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 / (p : ℝ)) * (p : ℝ) ^ (-ε)) Filter.atTop (nhds (primeZetaReal (1 + ε))) := by
    have h_limit : Summable (fun p : Nat.Primes => (1 / (p : ℝ)) * (p : ℝ) ^ (-ε)) := by
      have h_summable : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(1 + ε))) := by
        exact Summable.subtype ( Real.summable_nat_rpow.2 <| by linarith ) _;
      apply h_summable.congr
      intro p
      rw [show -(1+ε) = -1 + -ε by ring, Real.rpow_add (Nat.cast_pos.mpr p.2.pos),
        Real.rpow_neg_one, one_div]
    rw [h_primeZetaReal]
    let J (N : ℕ) := (Finset.range (N+1)).subtype Nat.Prime
    have ht : Tendsto J atTop atTop := by
      refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b.sup Subtype.val, ?_⟩
      intro N hn p hp
      exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.le_sup (f := Subtype.val) hp).trans hn)))
    refine (h_limit.hasSum.comp ht).congr' (Eventually.of_forall fun N => ?_)
    change (∑ p ∈ J N, 1 / (p : ℝ) * (p : ℝ)^(-ε)) = _
    unfold J
    exact Finset.sum_subtype_eq_sum_filter (s := Finset.range (N + 1)) (p := Nat.Prime) (fun p : ℕ => 1 / (p : ℝ) * (p : ℝ)^(-ε))
  have h_limit_zero : Filter.Tendsto (fun N : ℕ => (∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 / (p : ℝ))) * (N + 1 : ℝ) ^ (-ε)) Filter.atTop (nhds 0) := by
    -- We'll use the fact that $\sum_{p \leq N} \frac{1}{p}$ is bounded above by $\log \log N + C$ for some value $C$.
    have h_bound : ∃ C : ℝ, ∀ N : ℕ, N ≥ 2 → (∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 / (p : ℝ))) ≤ Real.log (Real.log N) + C := by
      obtain ⟨ M, hM ⟩ := prime_reciprocal_sum_convergence;
      have := hM.bddAbove_range;
      exact ⟨ this.choose, fun N hN => by linarith [ this.choose_spec ( Set.mem_range_self N ) ] ⟩;
    -- Using the bound, we can show that the limit is zero.
    obtain ⟨C, hC⟩ := h_bound;
    have h_lim_zero : Filter.Tendsto (fun N : ℕ => (Real.log (Real.log N) + C) * (N + 1 : ℝ) ^ (-ε)) Filter.atTop (nhds 0) := by
      -- We'll use the fact that $(N + 1)^{-\epsilon}$ tends to $0$ faster than $\log \log N$ tends to infinity.
      have h_lim_zero : Filter.Tendsto (fun N : ℕ => (Real.log (Real.log N)) * (N + 1 : ℝ) ^ (-ε)) Filter.atTop (nhds 0) := by
        -- We can use the fact that $(N + 1)^{-\epsilon}$ tends to $0$ faster than $\log \log N$ tends to infinity.
        have h_lim_zero : Filter.Tendsto (fun N : ℕ => (Real.log N) * (N : ℝ) ^ (-ε)) Filter.atTop (nhds 0) := by
          -- Let $y = \log x$, therefore the expression becomes $\frac{y}{e^{y \epsilon}}$.
          suffices h_log : Filter.Tendsto (fun y : ℝ => y * Real.exp (-y * ε)) Filter.atTop (nhds 0) by
            have := h_log.comp ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
            refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with N hN using by simp +decide [ Real.rpow_def_of_pos ( Nat.cast_pos.mpr hN ), mul_comm ] );
          -- Let $z = y \epsilon$, therefore the expression becomes $\frac{z}{e^z}$.
          suffices h_z : Filter.Tendsto (fun z : ℝ => z * Real.exp (-z)) Filter.atTop (nhds 0) by
            have := h_z.comp ( Filter.tendsto_id.atTop_mul_const hε );
            convert this.div_const ε using 2 <;> norm_num [ div_eq_mul_inv, mul_assoc, mul_comm ε, hε.ne' ];
          convert ( Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 ) using 2 ; norm_num;
        refine' squeeze_zero_norm' _ h_lim_zero;
        filter_upwards [ Filter.eventually_gt_atTop 2 ] with N hN;
        rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.log_nonneg ( show 1 ≤ Real.log N by rw [ Real.le_log_iff_exp_le ( by positivity ) ] ; exact Real.exp_one_lt_d9.le.trans ( by norm_num; linarith [ show ( N : ℝ ) ≥ 3 by norm_cast ] ) ) ) ( Real.rpow_nonneg ( by positivity ) _ ) ) ];
        exact mul_le_mul ( Real.log_le_sub_one_of_pos ( Real.log_pos ( by norm_cast; linarith ) ) |> le_trans <| by linarith ) ( by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith [ show ( N : ℝ ) ≥ 3 by norm_cast ] ) ( by positivity ) ( by exact Real.log_nonneg <| by linarith [ show ( N : ℝ ) ≥ 3 by norm_cast ] );
      simpa [ add_mul ] using h_lim_zero.add ( tendsto_const_nhds.mul ( tendsto_rpow_neg_atTop hε |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) );
    refine' squeeze_zero_norm' _ h_lim_zero;
    filter_upwards [ Filter.eventually_ge_atTop 2 ] with N hN using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Finset.sum_nonneg fun _ _ => by positivity ) ( by positivity ) ) ] ; exact mul_le_mul_of_nonneg_right ( hC N hN ) ( by positivity ) ;
  have h_limit_sum : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (1 / (p : ℝ))) * ((n : ℝ) ^ (-ε) - (n + 1 : ℝ) ^ (-ε))) Filter.atTop (nhds (primeZetaReal (1 + ε))) := by
    simpa using h_limit.sub h_limit_zero |> Filter.Tendsto.congr ( by aesop );
  refine' tendsto_nhds_unique h_limit_sum _;
  have h_limit_sum : Summable (fun n : ℕ => if n ≥ 2 then (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), (1 / (p : ℝ))) * ((n : ℝ) ^ (-ε) - (n + 1 : ℝ) ^ (-ε)) else 0) := by
    rw [ summable_iff_not_tendsto_nat_atTop_of_nonneg ];
    · intro H;
      convert not_tendsto_atTop_of_tendsto_nhds h_limit_sum _;
      convert H.comp ( Filter.tendsto_add_atTop_nat 1 ) using 2 ; norm_num [ Finset.sum_range_succ' ];
      erw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ add_comm, add_left_comm, add_assoc ];
      cases ‹_› <;> norm_num [ add_comm, add_left_comm, add_assoc, Finset.sum_range_succ' ];
    · intro n; split_ifs <;> norm_num;
      exact mul_nonneg ( Finset.sum_nonneg fun _ _ => by positivity ) ( sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith );
  convert h_limit_sum.hasSum.tendsto_sum_nat.comp ( Filter.tendsto_add_atTop_nat 1 ) using 1;
  ext ( _ | N ) <;> norm_num [ Finset.sum_range_succ' ];
  erw [ Finset.sum_Ico_eq_sum_range ] ; norm_num [ add_comm, add_left_comm, add_assoc ]

/-
Abelian theorem for bounded convergent sequences: if r(n) → 0 and r is bounded,
then ∑ r(n) · (n^{-ε} - (n+1)^{-ε}) → 0 as ε → 0+.
-/
lemma abelian_theorem_bounded_convergent (r : ℕ → ℝ) (hr_bdd : ∃ C, ∀ n, |r n| ≤ C)
    (hr_lim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ =>
      ∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  rcases hr_bdd with ⟨ C, hC ⟩ ; have := @hC 0 ; norm_num at this ⊢;
  -- For any $\delta > 0$, choose $N$ large enough that $\sup_{n > N} |r(n)| < \delta$.
  have h_sup : ∀ δ > 0, ∃ N : ℕ, ∀ n > N, |r n| < δ := by
    exact fun δ δ_pos => by rcases Metric.tendsto_atTop.mp hr_lim δ δ_pos with ⟨ N, hN ⟩ ; exact ⟨ N, fun n hn => by simpa using hN n hn.le ⟩ ;
  -- For any $\delta > 0$, choose $N$ large enough that $\sup_{n > N} |r(n)| < \delta$. Then for $\varepsilon$ sufficiently small, the sum can be bounded.
  have h_bound : ∀ δ > 0, ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → |∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)| ≤ C * (2 ^ (-ε) - (N + 1 : ℝ) ^ (-ε)) + δ * (N + 1 : ℝ) ^ (-ε) := by
    intro δ hδ_pos
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n > N, |r n| < δ := h_sup δ hδ_pos
    use N + 1
    intro ε hε_pos hε_lt_1
    have h_split : |∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)| ≤ |∑ n ∈ Finset.Icc 2 (N + 1), r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| + |∑' n : ℕ, (if n > N + 1 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)| := by
      have h_split : ∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = (∑ n ∈ Finset.Icc 2 (N + 1), r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))) + (∑' n : ℕ, (if n > N + 1 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) := by
        have h_split : ∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = ∑' n : ℕ, (if n ≥ 2 ∧ n ≤ N + 1 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + ∑' n : ℕ, (if n > N + 1 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
          rw [ ← Summable.tsum_add ];
          · grind;
          · refine' summable_of_ne_finset_zero _;
            exacts [ Finset.Icc 2 ( N + 1 ), fun n hn => if_neg fun h => hn <| Finset.mem_Icc.mpr ⟨ by linarith, by linarith ⟩ ];
          · have h_summable : Summable (fun n : ℕ => r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))) := by
              have h_summable : Summable (fun n : ℕ => (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) := by
                have h_telescope : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-ε) - (n + 2 : ℝ) ^ (-ε)) = 1 - (N + 1 : ℝ) ^ (-ε) := by
                  exact fun N => by induction' N with N ih <;> norm_num [ add_assoc, Finset.sum_range_succ ] at * ; linarith;
                rw [ ← summable_nat_add_iff 1 ];
                rw [ summable_iff_not_tendsto_nat_atTop_of_nonneg ];
                · norm_num [ add_assoc, h_telescope ];
                  exact not_tendsto_atTop_of_tendsto_nhds ( tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop ( by linarith ) |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) );
                · exact fun n => sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith;
              exact Summable.of_norm <| by simpa [ abs_mul ] using Summable.of_nonneg_of_le ( fun n => mul_nonneg ( abs_nonneg _ ) ( abs_nonneg _ ) ) ( fun n => mul_le_mul_of_nonneg_right ( hC n ) ( abs_nonneg _ ) ) ( h_summable.norm.mul_left C ) ;
            rw [ ← summable_nat_add_iff ( N + 2 ) ] at *;
            exact h_summable.congr fun n => by rw [ if_pos ( by linarith ) ] ;
        convert h_split using 2;
        rw [ tsum_eq_sum ];
        exacts [ Finset.sum_congr rfl fun x hx => by rw [ if_pos ⟨ by linarith [ Finset.mem_Icc.mp hx ], by linarith [ Finset.mem_Icc.mp hx ] ⟩ ], fun x hx => if_neg <| by simpa using hx ];
      grind +qlia;
    -- Bound the first part of the sum.
    have h_first_part : |∑ n ∈ Finset.Icc 2 (N + 1), r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| ≤ C * (2 ^ (-ε) - (N + 2 : ℝ) ^ (-ε)) := by
      have h_first_part : |∑ n ∈ Finset.Icc 2 (N + 1), r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| ≤ C * ∑ n ∈ Finset.Icc 2 (N + 1), ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) := by
        rw [ Finset.mul_sum _ _ _ ];
        exact le_trans ( Finset.abs_sum_le_sum_abs _ _ ) ( Finset.sum_le_sum fun i hi => by rw [ abs_mul, abs_of_nonneg ( sub_nonneg_of_le <| Real.rpow_le_rpow_of_nonpos ( by norm_cast; linarith [ Finset.mem_Icc.mp hi ] ) ( by linarith ) <| by linarith ) ] ; exact mul_le_mul_of_nonneg_right ( hC i ) <| sub_nonneg_of_le <| Real.rpow_le_rpow_of_nonpos ( by norm_cast; linarith [ Finset.mem_Icc.mp hi ] ) ( by linarith ) <| by linarith );
      convert h_first_part using 2;
      erw [ Finset.sum_Ico_eq_sum_range ];
      convert rfl using 1;
      convert Finset.sum_range_sub' _ _ using 3 <;> push_cast <;> ring;
    -- Bound the second part of the sum.
    have h_second_part : |∑' n : ℕ, (if n > N + 1 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)| ≤ δ * ∑' n : ℕ, (if n > N + 1 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
      rw [ ← tsum_mul_left ];
      have h_second_part : ∀ n : ℕ, |(if n > N + 1 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)| ≤ δ * (if n > N + 1 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
        intro n; split_ifs <;> norm_num [ abs_mul, abs_of_nonneg, Real.rpow_nonneg, hε_pos.le ];
        rw [ abs_of_nonneg ( sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith ) ] ; exact mul_le_mul_of_nonneg_right ( le_of_lt <| hN n <| by linarith ) <| sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith;
      refine' le_trans ( le_of_eq ( by rw [ ← Real.norm_eq_abs ] ) ) ( le_trans ( norm_tsum_le_tsum_norm _ ) _ );
      · refine' Summable.of_nonneg_of_le ( fun n => abs_nonneg _ ) ( fun n => h_second_part n ) _;
        refine' Summable.mul_left _ _;
        rw [ ← summable_nat_add_iff ( N + 2 ) ];
        -- The series $\sum_{n=0}^{\infty} (n + N + 2)^{-\epsilon} - (n + N + 3)^{-\epsilon}$ is a telescoping series.
        have h_telescoping : ∀ N : ℕ, Summable (fun n : ℕ => (n + N + 2 : ℝ) ^ (-ε) - (n + N + 3 : ℝ) ^ (-ε)) := by
          intro N;
          refine' summable_iff_not_tendsto_nat_atTop_of_nonneg ( fun n => sub_nonneg_of_le <| Real.rpow_le_rpow_of_nonpos ( by positivity ) ( by linarith ) <| by linarith ) |>.2 _;
          -- The series $\sum_{n=0}^{\infty} \left( (n + N + 2)^{-\epsilon} - (n + N + 3)^{-\epsilon} \right)$ is a telescoping series, so most terms cancel out.
          have h_telescoping : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i + N + 2 : ℝ) ^ (-ε) - (i + N + 3 : ℝ) ^ (-ε)) = (N + 2 : ℝ) ^ (-ε) - (n + N + 2 : ℝ) ^ (-ε) := by
            exact fun n => by convert Finset.sum_range_sub' _ _ using 3 <;> push_cast <;> ring;
          exact fun h => absurd ( h.congr h_telescoping ) ( by exact not_tendsto_atTop_of_tendsto_nhds ( by simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_mono ( fun n => by linarith ) tendsto_natCast_atTop_atTop ) ) );
        convert h_telescoping N using 2 ; norm_num ; ring;
        rw [ if_pos ( by linarith ) ];
      · refine' Summable.tsum_le_tsum h_second_part _ _;
        · refine' Summable.of_nonneg_of_le ( fun n => norm_nonneg _ ) ( fun n => h_second_part n ) _;
          refine' Summable.mul_left _ _;
          rw [ ← summable_nat_add_iff ( N + 2 ) ];
          -- The series $\sum_{n=0}^{\infty} \left( (n + N + 2)^{-\epsilon} - (n + N + 3)^{-\epsilon} \right)$ is a telescoping series.
          have h_telescoping : ∀ N : ℕ, Summable (fun n : ℕ => ((n + N + 2 : ℝ) ^ (-ε) - (n + N + 3 : ℝ) ^ (-ε))) := by
            intro N;
            refine' summable_iff_not_tendsto_nat_atTop_of_nonneg ( fun n => sub_nonneg_of_le <| Real.rpow_le_rpow_of_nonpos ( by positivity ) ( by linarith ) <| by linarith ) |>.2 _;
            -- The series $\sum_{n=0}^{\infty} \left( (n + N + 2)^{-\epsilon} - (n + N + 3)^{-\epsilon} \right)$ is a telescoping series, so most terms cancel out.
            have h_telescoping : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i + N + 2 : ℝ) ^ (-ε) - (i + N + 3 : ℝ) ^ (-ε)) = (N + 2 : ℝ) ^ (-ε) - (n + N + 2 : ℝ) ^ (-ε) := by
              exact fun n => by convert Finset.sum_range_sub' _ _ using 3 <;> push_cast <;> ring;
            exact fun h => absurd ( h.congr h_telescoping ) ( by exact not_tendsto_atTop_of_tendsto_nhds ( by simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_mono ( fun n => by linarith ) tendsto_natCast_atTop_atTop ) ) );
          convert h_telescoping N using 2 ; norm_num ; ring;
          rw [ if_pos ( by linarith ) ];
        · refine' Summable.mul_left _ _;
          rw [ ← summable_nat_add_iff ( N + 2 ) ];
          -- The series $\sum_{n=0}^{\infty} \left( \frac{1}{(n+N+2)^{\varepsilon}} - \frac{1}{(n+N+3)^{\varepsilon}} \right)$ is a telescoping series.
          have h_telescoping : ∀ N : ℕ, Summable (fun n : ℕ => (n + N + 2 : ℝ) ^ (-ε) - (n + N + 3 : ℝ) ^ (-ε)) := by
            intro N;
            refine' summable_iff_not_tendsto_nat_atTop_of_nonneg ( fun n => sub_nonneg_of_le <| Real.rpow_le_rpow_of_nonpos ( by positivity ) ( by linarith ) <| by linarith ) |>.2 _;
            -- The series $\sum_{n=0}^{\infty} \left( (n + N + 2)^{-\epsilon} - (n + N + 3)^{-\epsilon} \right)$ is a telescoping series, so most terms cancel out.
            have h_telescoping : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i + N + 2 : ℝ) ^ (-ε) - (i + N + 3 : ℝ) ^ (-ε)) = (N + 2 : ℝ) ^ (-ε) - (n + N + 2 : ℝ) ^ (-ε) := by
              exact fun n => by convert Finset.sum_range_sub' _ _ using 3 <;> push_cast <;> ring;
            exact fun h => absurd ( h.congr h_telescoping ) ( by exact not_tendsto_atTop_of_tendsto_nhds ( by simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_mono ( fun n => by linarith ) tendsto_natCast_atTop_atTop ) ) );
          convert h_telescoping N using 2 ; norm_num ; ring;
          rw [ if_pos ( by linarith ) ];
    -- The series $\sum_{n=N+2}^{\infty} (n^{-\varepsilon} - (n+1)^{-\varepsilon})$ is a telescoping series.
    have h_telescoping : ∑' n : ℕ, (if n > N + 1 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = (N + 2 : ℝ) ^ (-ε) := by
      have h_telescoping : ∀ M : ℕ, M > N + 1 → ∑ n ∈ Finset.range (M + 1), (if n > N + 1 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = (N + 2 : ℝ) ^ (-ε) - (M + 1 : ℝ) ^ (-ε) := by
        intro M hM; induction hM <;> simp_all +decide [ Finset.sum_range_succ ] ;
        · rw [ Finset.sum_eq_zero fun x hx => if_neg ( by linarith [ Finset.mem_range.mp hx ] ) ] ; ring;
        · rw [ if_pos ( by linarith ) ] ; ring;
      have h_telescoping_limit : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), (if n > N + 1 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) Filter.atTop (nhds ((N + 2 : ℝ) ^ (-ε))) := by
        rw [ Filter.tendsto_congr' ( Filter.eventuallyEq_of_mem ( Filter.Ioi_mem_atTop ( N + 1 ) ) h_telescoping ) ];
        simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop );
      refine' HasSum.tsum_eq _;
      rw [ hasSum_iff_tendsto_nat_of_nonneg ];
      · rwa [ ← Filter.tendsto_add_atTop_iff_nat ];
      · intro n; split_ifs <;> first | positivity | exact sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith;
    grind;
  -- As $\varepsilon \to 0^+$, $(N+1)^{-\varepsilon} \to 1$, so the bound tends to $C \cdot (1 - 1) + \delta \cdot 1 = \delta$.
  have h_tendsto : ∀ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → |∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)| ≤ 2 * δ := by
    intros δ hδ_pos
    obtain ⟨N, hN⟩ := h_bound δ hδ_pos
    have h_lim : Filter.Tendsto (fun ε : ℝ => C * (2 ^ (-ε) - (N + 1 : ℝ) ^ (-ε)) + δ * (N + 1 : ℝ) ^ (-ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * (1 - 1) + δ * 1)) := by
      have hp (a : ℝ) (ha : 0 < a) :
          Tendsto (fun ε : ℝ => a ^ (-ε)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
        have h : Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-0)) :=
          continuousWithinAt_id.neg
        simpa using! (tendsto_const_nhds (x := a)).rpow h (Or.inl ha.ne')
      exact (tendsto_const_nhds.mul ((hp 2 (by norm_num)).sub (hp (N+1) (by positivity)))).add
        (tendsto_const_nhds.mul (hp (N+1) (by positivity)))
    have := Metric.tendsto_nhdsWithin_nhds.mp h_lim δ hδ_pos;
    obtain ⟨ ε₀, hε₀_pos, hε₀ ⟩ := this; exact ⟨ Min.min ε₀ 1, lt_min hε₀_pos zero_lt_one, fun ε hε₁ hε₂ => le_trans ( hN ε hε₁ ( lt_of_lt_of_le hε₂ ( min_le_right _ _ ) ) ) ( by linarith [ abs_lt.mp ( hε₀ hε₁ ( by simpa [ abs_of_pos hε₁ ] using lt_of_lt_of_le hε₂ ( min_le_left _ _ ) ) ) ] ) ⟩ ;
  rw [ Metric.tendsto_nhdsWithin_nhds ];
  exact fun ε hε => by rcases h_tendsto ( ε / 4 ) ( by positivity ) with ⟨ δ, hδ, H ⟩ ; exact ⟨ δ, hδ, fun x hx₁ hx₂ => by simpa [ abs_mul ] using lt_of_le_of_lt ( H x hx₁ ( by linarith [ abs_lt.mp hx₂ ] ) ) ( by linarith ) ⟩ ;

end
end Erdos696.Mertens
end

/- Erdos1212Kernel.Analytic.MertensIntegral -/
section
/- Adapted for Lean 4.35 from Jayyhk/erdos-lean, Apache-2.0,
   32434b3a0859bb1e485fa7e530f38eee73a3debf, problems/696/Erdos696.lean.
   Mertens portion used by Alex Chengyu Li's proof of Erdos 1212,
   crabsatellite/erdos-1212-visible-lattice-path at
   400001f0847afe36a26c588d34445210dbdc116e. -/

namespace Erdos696.Mertens
open scoped BigOperators Topology
open Nat Real Finset Filter MeasureTheory ArithmeticFunction
noncomputable section

/-! ### Helper lemmas -/

/-- The integral of log(u) * exp(-u) over (0, ∞) equals -γ (Euler-Mascheroni value). -/
lemma gamma_integral :
    ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) =
    -Real.eulerMascheroniConstant := by
  convert ( HasDerivAt.deriv ( Real.hasDerivAt_Gamma_one ) ) using 1;
  have h_gamma_deriv : deriv Gamma 1 = ∫ u in Set.Ioi 0, Real.log u * Real.exp (-u) := by
    have h_lim : Filter.Tendsto (fun s : ℝ => (Gamma s - Gamma 1) / (s - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (∫ u in Set.Ioi 0, Real.log u * Real.exp (-u))) := by
      have h_dominate : ∀ s ∈ Set.Ioo (1 : ℝ) 2, ∀ u ∈ Set.Ioi 0, abs ((u^(s-1) - 1) / (s - 1) * Real.exp (-u)) ≤ abs (Real.log u) * Real.exp (-u) * (u + 1) := by
        have h_mean_value : ∀ s ∈ Set.Ioo (1 : ℝ) 2, ∀ u ∈ Set.Ioi 0, ∃ c ∈ Set.Ioo 0 (s - 1), u^(s-1) - 1 = (s - 1) * Real.log u * u^c := by
          intro s hs u hu;
          have := exists_deriv_eq_slope ( f := fun x => u ^ x ) ( show 0 < s - 1 by linarith [ hs.1 ] );
          norm_num [ Real.rpow_def_of_pos hu, mul_comm ] at *;
          exact this ( Continuous.continuousOn <| by continuity ) ( Differentiable.differentiableOn <| by norm_num ) |> fun ⟨ c, hc₁, hc₂ ⟩ => ⟨ c, hc₁, by rw [ eq_div_iff ] at hc₂ <;> linarith ⟩;
        intro s hs u hu; obtain ⟨ c, hc₁, hc₂ ⟩ := h_mean_value s hs u hu; rw [ hc₂ ] ; simp +decide [ abs_mul, abs_div, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv ] ;
        by_cases h : s - 1 = 0 <;> simp_all +decide [ ne_of_gt ];
        by_cases hu₁ : u ≤ 1;
        · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg hu.le _ ) ] ; exact le_trans ( Real.rpow_le_one hu.le hu₁ hc₁.1.le ) ( by linarith ) ) ( by positivity );
        · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg hu.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( by positivity );
      have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => abs (Real.log u) * Real.exp (-u) * (u + 1)) (Set.Ioi 0) := by
        have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => abs (Real.log u) * Real.exp (-u) * u) (Set.Ioi 0) := by
          have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-u) * abs (Real.log u)) (Set.Ioi 0) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-u) * Real.log u) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-u) * Real.log u) (Set.Ioc 0 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.log u) (Set.Ioc 0 1) := by
                  exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                refine' h_integrable.norm.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.aestronglyMeasurable );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ mul_right_comm ] ; exact by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr hx.1.le ) <| by positivity;
              have h_integrable' : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-u) * Real.log u) (Set.Ioi 1) := by
                have h_integrable' : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-u) * u) (Set.Ioi 1) := by
                  have h_integrable' : MeasureTheory.IntegrableOn (fun u : ℝ => u^2 * Real.exp (-u)) (Set.Ioi 1) := by
                    have h_gamma : ∫ u in Set.Ioi 0, u^2 * Real.exp (-u) = Real.Gamma 3 := by
                      rw [ Real.Gamma_eq_integral ( by norm_num ) ];
                      norm_cast ; ac_rfl;
                    exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                  exact h_integrable'.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
                refine' h_integrable'.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with u hu using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ hu.out ] ) ( Real.exp_nonneg _ ) ) ( Real.log_nonneg ( by linarith [ hu.out ] ) ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ hu.out ] ) ) ( by linarith [ hu.out ] ) ) ( mul_nonneg ( by linarith [ hu.out ] ) ( Real.exp_nonneg _ ) ) ;
              convert h_integrable.union h_integrable' using 1 ; norm_num;
            refine' h_integrable.norm.congr _;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with u hu using by rw [ Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu.out.le, abs_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ;
          exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
        have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => abs (Real.log u) * Real.exp (-u)) (Set.Ioi 0) := by
          have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => abs (Real.log u) * Real.exp (-u)) (Set.Ioc 0 1) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => abs (Real.log u)) (Set.Ioc 0 1) := by
              have h_integrable : ∫ u in Set.Ioc 0 1, abs (Real.log u) = 1 := by
                rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ), ← intervalIntegral.integral_of_le ] <;> norm_num;
              exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; norm_num );
            refine' h_integrable.mono' _ _;
            · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with u hu using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr hu.1.le ) <| abs_nonneg <| Real.log u;
          have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => abs (Real.log u) * Real.exp (-u)) (Set.Ioi 1) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Set.Ioi 1) := by
              have := @integral_rpow_mul_exp_neg_rpow 1;
              specialize @this 1 ; norm_num at this;
              exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ( Set.Ioi_subset_Ioi zero_le_one );
            refine' h_integrable.mono' _ _;
            · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with u hu using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg hu.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ hu.out ] ) ) ( by linarith [ hu.out ] ) ) ( by positivity ) ;
          convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun u : ℝ => |Real.log u| * Real.exp ( -u ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun u : ℝ => |Real.log u| * Real.exp ( -u ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
        simp_all +decide [ mul_add ];
        exact MeasureTheory.Integrable.add ‹_› ‹_›;
      have h_dominated_convergence : Filter.Tendsto (fun s : ℝ => ∫ u in Set.Ioi 0, (u^(s-1) - 1) / (s - 1) * Real.exp (-u)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (∫ u in Set.Ioi 0, Real.log u * Real.exp (-u))) := by
        apply_rules [ MeasureTheory.tendsto_integral_filter_of_dominated_convergence ];
        · filter_upwards [ self_mem_nhdsWithin ] with s hs using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
        · filter_upwards [ Ioo_mem_nhdsGT one_lt_two ] with s hs using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun u hu => h_dominate s hs u hu;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with u hu;
          have h_lim : Filter.Tendsto (fun s : ℝ => (u^(s-1) - 1) / (s - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log u)) := by
            have h_pointwise : HasDerivAt (fun s : ℝ => u^(s-1)) (Real.log u) 1 := by
              convert HasDerivAt.rpow ( hasDerivAt_const _ _ ) ( hasDerivAt_id 1 |> HasDerivAt.sub <| hasDerivAt_const _ _ ) _ using 1 <;> aesop;
            rw [ hasDerivAt_iff_tendsto_slope ] at h_pointwise;
            convert h_pointwise.mono_left <| nhdsWithin_mono _ _ using 2 <;> norm_num [ div_eq_inv_mul, slope_def_field ];
          exact h_lim.mul tendsto_const_nhds;
      refine' h_dominated_convergence.congr' _;
      filter_upwards [ Ioo_mem_nhdsGT one_lt_two ] with s hs;
      have h_split : ∫ u in Set.Ioi 0, (u^(s-1) - 1) * Real.exp (-u) = (∫ u in Set.Ioi 0, u^(s-1) * Real.exp (-u)) - (∫ u in Set.Ioi 0, Real.exp (-u)) := by
        rw [ ← MeasureTheory.integral_sub ] ; congr ; ext u ; ring;
        · have h_gamma : ∫ u in Set.Ioi 0, u^(s-1) * Real.exp (-u) = Real.Gamma s := by
            rw [ Real.Gamma_eq_integral ( by linarith [ hs.1 ] ) ] ; congr ; ext ; ring;
          exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; linarith [ Real.Gamma_pos_of_pos ( show 0 < s by linarith [ hs.1 ] ) ] );
        · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
      simp_all +decide [ div_mul_eq_mul_div, MeasureTheory.integral_div ];
      rw [ Real.Gamma_eq_integral ( by linarith : 0 < s ) ];
      simp +decide [ mul_comm, integral_exp_Iic ]
    refine' tendsto_nhds_unique _ h_lim;
    have h_deriv : HasDerivAt Gamma (deriv Gamma 1) 1 := by
      exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m => by linarith );
    rw [ hasDerivAt_iff_tendsto_slope ] at h_deriv;
    convert h_deriv.mono_left <| nhdsWithin_mono _ _ using 2 <;> norm_num [ div_eq_inv_mul, slope ];
  exact h_gamma_deriv.symm

/-- The integral of exp(-u) over (a, b] equals exp(-a) - exp(-b). -/
lemma integral_exp_neg_Ioc (a b : ℝ) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, Real.exp (-u) = Real.exp (-a) - Real.exp (-b) := by
  rw [ ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_neg ] ; norm_num

/-- The integral of |log u| over (0, δ] tends to 0 as δ → 0+. -/
lemma integral_abs_log_near_zero_tendsto :
    Tendsto (fun δ : ℝ => ∫ u in Set.Ioc 0 δ, |Real.log u|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h_small_delta : ∀ δ > 0, δ ≤ 1 → ∫ u in Set.Ioc 0 δ, |Real.log u| = δ * (1 - Real.log δ) := by
    intro δ hδ_pos hδ_le_one
    have h_integral : ∫ u in Set.Ioc (0 : ℝ) δ, |Real.log u| = ∫ u in Set.Ioc (0 : ℝ) δ, -Real.log u := by
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ abs_of_nonpos ( Real.log_nonpos hx.1.le ( hx.2.trans hδ_le_one ) ) ] ;
    rw [ h_integral, ← intervalIntegral.integral_of_le hδ_pos.le ];
    norm_num [ hδ_pos.le ] ; ring;
  have h_lim : Filter.Tendsto (fun δ : ℝ => δ * (1 - Real.log δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := Real.continuous_mul_log.tendsto 0;
    simpa [ mul_sub ] using Filter.Tendsto.mono_left ( Filter.tendsto_id.mul_const ( 1 : ℝ ) |> Filter.Tendsto.sub <| this ) nhdsWithin_le_nhds;
  exact Filter.Tendsto.congr' ( Filter.eventuallyEq_of_mem ( Ioo_mem_nhdsGT zero_lt_one ) fun x hx => by rw [ h_small_delta x hx.1 hx.2.le ] ) h_lim

/-- For n ≥ 2 and ε ∈ (0, 1], n^{-ε} - (n+1)^{-ε} ≤ ε/n. -/
lemma rpow_diff_le_eps_div (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) ≤ ε / n := by
  obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo (n : ℝ) (n + 1), deriv (fun x : ℝ => x ^ (-ε)) c = ((n + 1 : ℝ) ^ (-ε) - (n : ℝ) ^ (-ε)) / ((n + 1 : ℝ) - n) := by
    have := exists_deriv_eq_slope ( f := fun x => x ^ ( -ε ) ) ( show ( n : ℝ ) < ( n + 1 ) by norm_num );
    exact this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow ( continuousAt_id ) continuousAt_const <| Or.inl <| by linarith [ hx.1, show ( n : ℝ ) ≥ 2 by norm_cast ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by apply_rules [ DifferentiableAt.rpow ] <;> norm_num ; linarith [ hx.1, show ( n : ℝ ) ≥ 2 by norm_cast ] );
  norm_num [ show c ≠ 0 by linarith [ hc.1.1 ] ] at hc;
  rw [ show ( -ε - 1 : ℝ ) = - ( 1 + ε ) by ring, Real.rpow_neg ( by linarith ) ] at hc;
  ring_nf at *;
  nlinarith [ inv_anti₀ ( by positivity ) ( show ( c : ℝ ) ^ ( 1 + ε ) ≥ n by exact le_trans ( by norm_num ) ( Real.rpow_le_rpow ( by positivity ) hc.1.1.le ( by positivity ) ) |> le_trans <| Real.rpow_le_rpow_of_exponent_le ( by linarith [ show ( n :ℝ ) ≥ 2 by norm_cast ] ) ( show 1 + ε ≥ 1 by linarith ) ) ]

/-- For n ≥ 2, ε > 0, and u ∈ [ε log n, ε log(n+1)]:
|log u - log(ε log n)| ≤ 1/(n log n). -/
lemma log_diff_on_interval (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (u : ℝ) (hu1 : ε * Real.log n ≤ u) (hu2 : u ≤ ε * Real.log ((n : ℝ) + 1)) :
    |Real.log u - Real.log (ε * Real.log n)| ≤ 1 / ((n : ℝ) * Real.log n) := by
  have h_mean_value : ∃ c ∈ Set.Ioo (ε * Real.log n) (ε * Real.log (n + 1)), Real.log u - Real.log (ε * Real.log n) = (u - ε * Real.log n) / c := by
    cases eq_or_lt_of_le hu1;
    · exact ⟨ ε * Real.log ( n + 1 ) / 2 + ε * Real.log n / 2, ⟨ by linarith [ show ε * Real.log ( n + 1 ) > ε * Real.log n from mul_lt_mul_of_pos_left ( Real.log_lt_log ( by positivity ) ( by norm_cast; linarith ) ) hε ], by linarith [ show ε * Real.log ( n + 1 ) > ε * Real.log n from mul_lt_mul_of_pos_left ( Real.log_lt_log ( by positivity ) ( by norm_cast; linarith ) ) hε ] ⟩, by aesop ⟩;
    · have := exists_deriv_eq_slope ( Real.log ) ‹_›;
      norm_num at *;
      exact this ( continuousOn_of_forall_continuousAt fun x hx => Real.continuousAt_log <| ne_of_gt <| lt_of_lt_of_le ( mul_pos hε <| Real.log_pos <| Nat.one_lt_cast.mpr hn ) hx.1 ) ( fun x hx => DifferentiableAt.differentiableWithinAt <| Real.differentiableAt_log <| ne_of_gt <| lt_of_lt_of_le ( mul_pos hε <| Real.log_pos <| Nat.one_lt_cast.mpr hn ) hx.1.le ) |> fun ⟨ c, hc1, hc2 ⟩ => ⟨ c, ⟨ hc1.1, hc1.2.trans_le hu2 ⟩, by rw [ eq_div_iff ] at hc2 <;> ring_nf at * <;> linarith ⟩;
  obtain ⟨c, hc1, hc2⟩ := h_mean_value
  have h_bound : (u - ε * Real.log n) / c ≤ (Real.log (n + 1) - Real.log n) / Real.log n := by
    rw [ div_le_div_iff₀ ] <;> nlinarith [ hc1.1, hc1.2, Real.log_pos <| show ( n:ℝ ) > 1 by norm_cast, Real.log_lt_log ( by positivity ) <| show ( n:ℝ ) + 1 > n by norm_num ];
  have h_log_bound : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    rw [ ← Real.log_div ( by positivity ) ( by positivity ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by positivity ) ) ( by ring_nf; norm_num [ show n ≠ 0 by positivity ] ) ;
  rw [ abs_of_nonneg ( sub_nonneg_of_le <| Real.log_le_log ( by exact mul_pos hε <| Real.log_pos <| by norm_cast ) hu1 ) ] ; convert h_bound.trans <| div_le_div_of_nonneg_right h_log_bound <| Real.log_nonneg <| Nat.one_le_cast.2 <| by linarith using 1 ; ring;

/-- The series ∑_{n≥2} 1/(n² log n) converges. -/
lemma summable_inv_sq_log :
    Summable (fun n : ℕ => if (n : ℕ) ≥ 2 then 1 / ((n : ℝ) ^ 2 * Real.log n) else 0) := by
  have h_pseries : Summable (fun n : ℕ => if n ≥ 2 then 1 / (n ^ 2 * Real.log 2) else 0) := by
    rw [ ← summable_nat_add_iff 2 ];
    norm_num;
    exact Summable.mul_left _ <| by simpa using summable_nat_add_iff 2 |>.2 <| Real.summable_one_div_nat_pow.2 one_lt_two;
  refine Summable.of_nonneg_of_le ( fun n => by split_ifs <;> positivity ) ( fun n => ?_ ) h_pseries;
  split_ifs <;> first | positivity | gcongr ; norm_cast

/-- log ε * (1 - 2^{-ε}) → 0 as ε → 0+. -/
lemma log_eps_one_minus_rpow_tendsto :
    Tendsto (fun ε : ℝ => Real.log ε * (1 - (2 : ℝ) ^ (-ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h_approx : Filter.Tendsto (fun ε : ℝ => (1 - 2 ^ (-ε)) / ε) (𝓝[>] 0) (nhds (Real.log 2)) := by
    simpa [ div_eq_inv_mul, Real.rpow_def_of_pos ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.const_sub 1 <| HasDerivAt.exp <| HasDerivAt.const_mul ( -Real.log 2 ) <| hasDerivAt_id 0 );
  convert h_approx.mul ( Real.continuous_mul_log.continuousWithinAt ) using 2 <;> ring;
  by_cases h : ‹ℝ› = 0 <;> simp +decide [ h, mul_assoc, mul_comm, mul_left_comm ] ; ring

/-- The function log(u) * exp(-u) is integrable on (0, ∞). -/
lemma integrable_log_mul_exp_neg :
    IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
  have h_split : MeasureTheory.IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Set.Ioc 0 1) ∧ MeasureTheory.IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Set.Ioi 1) := by
    constructor;
    · have h_integrable_left : MeasureTheory.IntegrableOn (fun u => Real.log u) (Set.Ioc 0 1) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> norm_num;
      refine' h_integrable_left.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable_left.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul, Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_right ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1, hx.2 ] ) ;
    · have h_integrable : MeasureTheory.IntegrableOn (fun u => u * Real.exp (-u)) (Set.Ioi 1) := by
        have := @integral_rpow_mul_exp_neg_rpow 1;
        specialize @this 1 ; norm_num at this;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' h_integrable.mono' _ _;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( Real.log_nonneg hx.out.le ) ( Real.exp_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_nonneg _ ) ;
  convert h_split.1.union h_split.2 using 1 ; norm_num

/-- The integral of |log u * exp(-u)| over (0, δ] tends to 0 as δ → 0+. -/
lemma integral_log_exp_near_zero_tendsto :
    Tendsto (fun δ : ℝ => ∫ u in Set.Ioc 0 δ, |Real.log u * Real.exp (-u)|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h_log_abs : ∀ δ : ℝ, 0 < δ → ∫ u in Set.Ioc 0 δ, |Real.log u * Real.exp (-u)| ≤ ∫ u in Set.Ioc 0 δ, |Real.log u| := by
    intro δ hδ; refine' MeasureTheory.integral_mono_of_nonneg _ _ _ <;> norm_num [ abs_mul ];
    · exact Filter.eventually_inf_principal.mpr ( Filter.Eventually.of_forall fun x hx => by positivity );
    · have h_integrable : MeasureTheory.IntegrableOn (fun u => Real.log u) (Set.Ioc 0 δ) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le ] ; aesop;
      exact h_integrable.abs;
    · exact Filter.eventually_inf_principal.mpr ( Filter.Eventually.of_forall fun x hx => mul_le_of_le_one_right ( abs_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1 ] ) );
  refine' squeeze_zero_norm' _ integral_abs_log_near_zero_tendsto;
  filter_upwards [ self_mem_nhdsWithin ] with δ hδ using by rw [ Real.norm_of_nonneg ( MeasureTheory.integral_nonneg fun _ => abs_nonneg _ ) ] ; exact h_log_abs δ hδ

/-- The integral of |log u * exp(-u)| over (A, ∞) tends to 0 as A → ∞. -/
lemma integral_log_exp_tail_tendsto :
    Tendsto (fun A : ℝ => ∫ u in Set.Ioi A, |Real.log u * Real.exp (-u)|)
      atTop (𝓝 0) := by
  convert MeasureTheory.tendsto_setIntegral_of_antitone _ _ _ using 1;
  · rw [ show ( ⋂ n : ℝ, Set.Ioi n ) = ∅ by rw [ Set.eq_empty_iff_forall_notMem ] ; rintro x hx; exact absurd ( Set.mem_iInter.mp hx ( x + 1 ) ) ( by norm_num ) ] ; norm_num;
  · infer_instance;
  · exact fun i => measurableSet_Ioi;
  · exact fun x y hxy => Set.Ioi_subset_Ioi hxy;
  · use 1;
    have h_integrable : MeasureTheory.IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
      convert integrable_log_mul_exp_neg using 1;
    exact MeasureTheory.IntegrableOn.mono_set ( h_integrable.abs ) ( Set.Ioi_subset_Ioi zero_le_one )

/-! ### Change of variables and main Riemann sum lemma -/

/-
Change of variables: ε ∫₁^∞ log(log t) t^{-(1+ε)} dt = ε ∫₀^∞ log(u) exp(-εu) du.
Combined with laplace_log_identity, gives the value -γ - log ε.
-/
lemma laplace_log_change_var (ε : ℝ) (hε : 0 < ε) :
    ε * ∫ t in Set.Ioi (1 : ℝ), Real.log (Real.log t) * t ^ (-(1 + ε)) =
    -Real.eulerMascheroniConstant - Real.log ε := by
  -- Use the substitution $u = \log t$ to transform the integral.
  have h_subst : ∫ t in Set.Ioi 1, Real.log (Real.log t) * t ^ (-(1 + ε)) = ∫ u in Set.Ioi 0, Real.log u * Real.exp (-ε * u) := by
    -- Apply the substitution $u = \log t$ to transform the integral.
    have h_subst : ∫ t in Set.Ioi (1 : ℝ), Real.log (Real.log t) * t ^ (-(1 + ε)) = ∫ u in (fun t => Real.log t) '' Set.Ioi (1 : ℝ), Real.log u * Real.exp (-ε * u) := by
      rw [ MeasureTheory.integral_image_eq_integral_abs_deriv_smul ] <;> norm_num [ Real.deriv_log ];
      any_goals intro x hx; exact Real.hasDerivAt_log ( by linarith ) |> HasDerivAt.hasDerivWithinAt;
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => _ ; rw [ abs_of_pos ( inv_pos.mpr <| zero_lt_one.trans hx ) ] ; rw [ Real.rpow_def_of_pos ( zero_lt_one.trans hx ) ] ; ring;
        rw [ sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log ( zero_lt_one.trans hx ) ] ; ring;
      · exact fun x hx y hy hxy => Real.log_injOn_pos ( show 0 < x by linarith [ hx.out ] ) ( show 0 < y by linarith [ hy.out ] ) hxy;
    convert h_subst using 3 ; norm_num [ Set.ext_iff ];
  -- Use the substitution $v = \epsilon u$ to transform the integral.
  have h_subst_v : ∫ u in Set.Ioi 0, Real.log u * Real.exp (-ε * u) = (1 / ε) * ∫ v in Set.Ioi 0, (Real.log v - Real.log ε) * Real.exp (-v) := by
    have h_subst_v : ∫ u in Set.Ioi 0, Real.log u * Real.exp (-ε * u) = (1 / ε) * ∫ v in Set.Ioi 0, Real.log (v / ε) * Real.exp (-v) := by
      have h_subst' : ∀ {f : ℝ → ℝ}, ∫ u in Set.Ioi 0, f u = (1 / ε) * ∫ v in Set.Ioi 0, f (v / ε) := by
        intro f; simp +decide [ div_eq_inv_mul, MeasureTheory.integral_const_mul, hε.ne' ] ;
        rw [ MeasureTheory.integral_comp_mul_left_Ioi ] <;> norm_num [ hε.ne' ];
        positivity;
      convert h_subst' using 3 ; ring_nf ; norm_num [ hε.ne' ];
      ac_rfl;
    exact h_subst_v.trans ( by refine' congr_arg _ ( MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [ Real.log_div hx.out.ne' hε.ne' ] ) );
  -- Use the fact that $\int_0^\infty \log v \exp(-v) dv = -\gamma$ and $\int_0^\infty \exp(-v) dv = 1$.
  have h_integrals : ∫ v in Set.Ioi 0, Real.log v * Real.exp (-v) = -Real.eulerMascheroniConstant ∧ ∫ v in Set.Ioi 0, Real.exp (-v) = 1 := by
    exact ⟨ by simpa using gamma_integral, by simpa using integral_exp_neg_Ioi 0 ⟩;
  simp_all +decide [ sub_mul ];
  rw [ MeasureTheory.integral_sub, MeasureTheory.integral_const_mul ] <;> norm_num [ h_integrals, hε.ne' ];
  · have := @integrable_log_mul_exp_neg;
    exact this;
  · exact MeasureTheory.Integrable.const_mul ( MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) _

/-- Splitting an integral at a point: ∫_{Ioi 0} f = ∫_{Ioc 0 δ} f + ∫_{Ioi δ} f -/
lemma integral_Ioi_split (δ : ℝ) (hδ : 0 < δ)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0)) :
    ∫ u in Set.Ioi 0, f u = (∫ u in Set.Ioc 0 δ, f u) + ∫ u in Set.Ioi δ, f u := by
  have h : Set.Ioi (0 : ℝ) = Set.Ioc 0 δ ∪ Set.Ioi δ := (Set.Ioc_union_Ioi_eq_Ioi hδ.le).symm
  simp only [h, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hf.mono_set Set.Ioc_subset_Ioi_self)
    (hf.mono_set (Set.Ioi_subset_Ioi hδ.le))]

/-
Decomposing ∫_{Ioi a₀} f as a tsum of integrals over (aₙ, aₙ₊₁] for a strictly monotone
sequence aₙ tending to ∞.
-/
lemma integral_Ioi_eq_tsum_Ioc (a : ℕ → ℝ) (ha : StrictMono a) (ha_lim : Tendsto a atTop atTop)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi (a 0))) :
    ∫ u in Set.Ioi (a 0), f u = ∑' n, ∫ u in Set.Ioc (a n) (a (n + 1)), f u := by
  convert MeasureTheory.integral_iUnion ?_ ?_ ?_ using 1;
  · congr with x;
    simp +zetaDelta at *;
    constructor <;> intro hx;
    · -- Since $a$ is strictly monotone and tends to infinity, there exists some $n$ such that $a n \geq x$.
      obtain ⟨n, hn⟩ : ∃ n, a n ≥ x := by
        exact ( ha_lim.eventually_ge_atTop x ) |> fun h => h.exists;
      contrapose! hn;
      exact Nat.recOn n ( by linarith ) hn;
    · exact lt_of_le_of_lt ( ha.monotone ( Nat.zero_le _ ) ) hx.choose_spec.1;
  · infer_instance;
  · exact fun i => measurableSet_Ioc;
  · exact fun i j hij => Set.disjoint_left.mpr fun x hx₁ hx₂ => hij <| le_antisymm ( le_of_not_gt fun hi => by linarith [ hx₁.1, hx₁.2, hx₂.1, hx₂.2, ha.monotone hi, ha.monotone ( Nat.succ_le_of_lt hi ) ] ) ( le_of_not_gt fun hj => by linarith [ hx₁.1, hx₁.2, hx₂.1, hx₂.2, ha.monotone hj, ha.monotone ( Nat.succ_le_of_lt hj ) ] );
  · refine' hf.mono_set _;
    exact Set.iUnion_subset fun i => Set.Ioc_subset_Ioi_self.trans ( Set.Ioi_subset_Ioi <| ha.monotone <| Nat.zero_le _ )

end
end Erdos696.Mertens
end

/- Erdos1212Kernel.Analytic.MertensRiemann -/
section
/- Adapted for Lean 4.35 from Jayyhk/erdos-lean, Apache-2.0,
   32434b3a0859bb1e485fa7e530f38eee73a3debf, problems/696/Erdos696.lean.
   Mertens portion used by Alex Chengyu Li's proof of Erdos 1212,
   crabsatellite/erdos-1212-visible-lattice-path at
   400001f0847afe36a26c588d34445210dbdc116e. -/

namespace Erdos696.Mertens
open scoped BigOperators Topology
open Nat Real Finset Filter MeasureTheory ArithmeticFunction
noncomputable section
private lemma series_error (a b c : ℕ → ℝ) (hb : Summable b) (hc : Summable c)
    (h : ∀ n, |a n - b n| ≤ c n) :
    |(∑' n, a n) - ∑' n, b n| ≤ ∑' n, c n := by
  have hd : Summable (fun n => ‖a n - b n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact h n) hc
  have ha : Summable a := by
    simpa using hd.of_norm.add hb
  rw [← ha.tsum_sub hb, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hd).trans
    (hd.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact h n) hc)

private lemma riemann_integral_sum (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => if n ≥ 2 then
      (∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.log u * Real.exp (-u))
      else 0) := by
  let a : ℕ → ℝ := fun n => ε * Real.log (n + 2)
  have ha : StrictMono a := fun i j hij =>
    mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) (by gcongr)) hε
  let S := fun n : ℕ => Set.Ioc (a n) (a (n+1))
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact Set.disjoint_left.mpr fun _ hi hj => (hj.1.not_ge (hi.2.trans (ha.monotone h')))
    · exact Set.disjoint_left.mpr fun _ hi hj => (hi.1.not_ge (hj.2.trans (ha.monotone h')))
  have hi : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (⋃ n, S n) :=
    integrable_log_mul_exp_neg.mono_set (Set.iUnion_subset fun n =>
      Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by
        exact mul_nonneg hε.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])))))
  rw [← summable_nat_add_iff 2]
  simpa [S, a, add_assoc, show (1:ℝ) + 2 = 2 + 1 by norm_num] using
    (MeasureTheory.hasSum_integral_iUnion (s := S) (fun _ => measurableSet_Ioc) hd hi).summable

private lemma riemann_term (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ n : ℕ, n ≥ 2 → |Real.log (ε * Real.log n) * (n ^ (-ε : ℝ) - (n + 1) ^ (-ε : ℝ)) - (∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.log u * Real.exp (-u))| ≤ ε / ((n : ℝ) ^ 2 * Real.log n) := by
  intro n hn
  have h_term : |Real.log (ε * Real.log n) * (n ^ (-ε : ℝ) - (n + 1) ^ (-ε : ℝ)) - (∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.log u * Real.exp (-u))| ≤ (∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), |Real.log (ε * Real.log n) - Real.log u| * Real.exp (-u)) := by
    have h_term : Real.log (ε * Real.log n) * (n ^ (-ε : ℝ) - (n + 1) ^ (-ε : ℝ)) = ∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.log (ε * Real.log n) * Real.exp (-u) := by
      rw [ ← intervalIntegral.integral_of_le ( mul_le_mul_of_nonneg_left ( Real.log_le_log ( by positivity ) ( by linarith ) ) hε.le ), intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg ] ; norm_num;
      rw [ Real.rpow_def_of_pos ( by positivity ), Real.rpow_def_of_pos ( by positivity ) ] ; ring ; norm_num;
    rw [ h_term, ← MeasureTheory.integral_sub ];
    · convert MeasureTheory.norm_integral_le_integral_norm ( _ : ℝ → ℝ ) using 1;
      norm_num [ ← sub_mul, abs_mul, Real.exp_pos ];
    · exact Continuous.integrableOn_Ioc ( by continuity );
    · exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun u hu => by exact ContinuousAt.mul ( Real.continuousAt_log ( by nlinarith [ hu.1, hu.2, show ( 0 :ℝ ) < ε * Real.log n by exact mul_pos hε ( Real.log_pos ( by norm_cast ) ) ] ) ) ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) |> fun h => h.mono_set ( Set.Ioc_subset_Icc_self );
  -- Using the bound from `log_diff_on_interval`, we get:
  have h_bound : ∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), |Real.log (ε * Real.log n) - Real.log u| * Real.exp (-u) ≤ ∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), (1 / ((n : ℝ) * Real.log n)) * Real.exp (-u) := by
    refine' MeasureTheory.setIntegral_mono_on _ _ _ _ <;> norm_num;
    · exact ContinuousOn.integrableOn_Icc ( by exact ContinuousOn.mul ( ContinuousOn.abs ( continuousOn_const.sub ( Real.continuousOn_log.mono <| by intro u hu; exact ne_of_gt <| lt_of_lt_of_le ( by exact mul_pos hε <| Real.log_pos <| by norm_cast ) hu.1 ) ) ) <| ContinuousOn.rexp <| ContinuousOn.neg continuousOn_id ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
    · exact Continuous.integrableOn_Ioc ( by continuity );
    · intro u hu₁ hu₂; rw [ abs_sub_comm ] ; gcongr;
      convert log_diff_on_interval n hn ε hε u hu₁.le hu₂ using 1 ; ring;
  -- Using the bound from `rpow_diff_le_eps_div`, we get:
  have h_bound2 : ∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.exp (-u) ≤ ε / (n : ℝ) := by
    rw [ ← intervalIntegral.integral_of_le ( mul_le_mul_of_nonneg_left ( Real.log_le_log ( by positivity ) ( by linarith ) ) hε.le ), intervalIntegral.integral_comp_neg ] ; norm_num;
    have := rpow_diff_le_eps_div n hn ε hε hε1; simp_all +decide [ Real.rpow_def_of_pos ( by positivity : 0 < ( n : ℝ ) ), Real.rpow_def_of_pos ( by positivity : 0 < ( n + 1 : ℝ ) ) ] ; ring_nf at *; aesop;
  simp_all +decide [ MeasureTheory.integral_const_mul ];
  refine le_trans h_term <| h_bound.trans ?_;
  convert mul_le_mul_of_nonneg_left h_bound2 ( show 0 ≤ ( Real.log n ) ⁻¹ * ( n : ℝ ) ⁻¹ by positivity ) using 1 ; ring;
/-
Quantitative bound: the Riemann sum T(ε) = ∑ log(ε log n)(n^{-ε} - (n+1)^{-ε})
is within O(ε) + o(1) of -γ.
-/
lemma riemann_sum_bound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |∑' n : ℕ, (if n ≥ 2 then
      Real.log (ε * Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))
    else 0) - (-Real.eulerMascheroniConstant)| ≤
    (∫ u in Set.Ioc 0 (ε * Real.log 2), |Real.log u * Real.exp (-u)|) +
    ε * ∑' n : ℕ, (if n ≥ 2 then 1 / ((n : ℝ) ^ 2 * Real.log n) else 0) := by
  -- The proof decomposes -γ = ∫_0^∞ log(u) e^{-u} du into pieces and bounds the Riemann sum error.
  have h_decomp : -Real.eulerMascheroniConstant = (∫ u in Set.Ioc 0 (ε * Real.log 2), Real.log u * Real.exp (-u)) + (∑' n : ℕ, if n ≥ 2 then (∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.log u * Real.exp (-u)) else 0) := by
    have h_decomp : -Real.eulerMascheroniConstant = (∫ u in Set.Ioc 0 (ε * Real.log 2), Real.log u * Real.exp (-u)) + (∑' n : ℕ, ∫ u in Set.Ioc (ε * Real.log (n + 2)) (ε * Real.log (n + 3)), Real.log u * Real.exp (-u)) := by
      rw [ ← gamma_integral, integral_Ioi_split, integral_Ioi_eq_tsum_Ioc ];
      case a => exact fun n => ε * Real.log ( n + 2 );
      all_goals norm_num [ add_assoc ];
      · exact fun n m hnm => mul_lt_mul_of_pos_left ( Real.log_lt_log ( by positivity ) ( by norm_cast; linarith ) ) hε;
      · exact Filter.Tendsto.const_mul_atTop hε ( Real.tendsto_log_atTop.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop );
      · exact MeasureTheory.IntegrableOn.mono_set ( integrable_log_mul_exp_neg ) ( Set.Ioi_subset_Ioi <| by positivity );
      · positivity;
      · exact integrable_log_mul_exp_neg
    rw [ h_decomp, ← tsum_eq_tsum_of_ne_zero_bij ];
    use fun x => x + 2;
    · aesop_cat;
    · intro x hx; use ⟨ x - 2, by
        rcases x with ( _ | _ | x ) <;> simp_all +decide [ Function.support ];
        exact_mod_cast hx ⟩ ; aesop;
    · norm_num [ add_assoc ];
  -- Applying the triangle inequality to the sum, we get:
  have h_triangle : |(∑' n : ℕ, if n ≥ 2 then Real.log (ε * Real.log n) * (n ^ (-ε : ℝ) - (n + 1) ^ (-ε : ℝ)) else 0) - (∑' n : ℕ, if n ≥ 2 then (∫ u in Set.Ioc (ε * Real.log n) (ε * Real.log (n + 1)), Real.log u * Real.exp (-u)) else 0)| ≤ ε * ∑' n : ℕ, if n ≥ 2 then (1 / ((n : ℝ) ^ 2 * Real.log n)) else 0 := by
    rw [← tsum_mul_left]
    refine series_error _ _ _ (riemann_integral_sum ε hε)
      (summable_inv_sq_log.mul_left ε) ?_
    intro n
    by_cases hn : n ≥ 2
    · simpa only [if_pos hn, mul_one_div] using riemann_term ε hε hε1 n hn
    · simp [hn]
  rw [h_decomp, add_comm (∫ u in Set.Ioc 0 (ε * Real.log 2), Real.log u * Real.exp (-u)),
    ← sub_sub, add_comm]
  refine (abs_sub _ _).trans (add_le_add h_triangle ?_)
  simpa only [Real.norm_eq_abs] using
    (MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc 0 (ε * Real.log 2)))
      (fun u : ℝ => Real.log u * Real.exp (-u)))

end
end Erdos696.Mertens
end

/- Erdos1212Kernel.Analytic.MertensLaplace -/
section
/- Adapted for Lean 4.35 from Jayyhk/erdos-lean, Apache-2.0,
   32434b3a0859bb1e485fa7e530f38eee73a3debf, problems/696/Erdos696.lean.
   Mertens portion used by Alex Chengyu Li's proof of Erdos 1212,
   crabsatellite/erdos-1212-visible-lattice-path at
   400001f0847afe36a26c588d34445210dbdc116e. -/

namespace Erdos696.Mertens
open scoped BigOperators Topology
open Nat Real Finset Filter MeasureTheory ArithmeticFunction
noncomputable section
/-
Key computation: the weighted sum of log log with Dirichlet weights tends to
-γ - log ε as ε → 0+. Uses Γ'(1) = -γ.
-/
lemma loglog_dirichlet_sum_tendsto :
    Tendsto (fun ε : ℝ =>
      (∑' n : ℕ, (if n ≥ 2 then
        Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))
      else 0)) + Real.log ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-Real.eulerMascheroniConstant)) := by
  -- By definition of $S(ε)$, we can write it as $T(ε) + \log ε(1 - 2^{-ε})$.
  have h_decomp : ∀ ε : ℝ, 0 < ε → (∑' n : ℕ, if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + Real.log ε = (∑' n : ℕ, if n ≥ 2 then Real.log (ε * Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + Real.log ε * (1 - (2 : ℝ) ^ (-ε)) := by
    intro ε hε
    have h_split : (∑' n : ℕ, if n ≥ 2 then Real.log (ε * Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = (∑' n : ℕ, if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + (∑' n : ℕ, if n ≥ 2 then Real.log ε * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
      rw [ ← Summable.tsum_add ];
      · congr with n ; split_ifs <;> simp_all +decide [ Real.log_mul, ne_of_gt ] ; ring;
        rw [ Real.log_mul ( by positivity ) ( by exact ne_of_gt ( Real.log_pos ( by norm_cast ) ) ) ] ; ring;
      · -- Since $\log(\log n)$ is bounded for $n \geq 2$, we can apply the comparison test.
        have h_bounded : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |Real.log (Real.log n)| ≤ C * n ^ (ε / 2) := by
          have h_bounded : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |Real.log (Real.log n)| ≤ C * Real.log n := by
            use 1;
            intro n hn; rw [ abs_le ] ; constructor <;> norm_num;
            · rw [ ← Real.log_inv ];
              exact Real.log_le_log ( by positivity ) ( by nlinarith [ Real.log_inv ( n : ℝ ), Real.log_le_sub_one_of_pos ( inv_pos.mpr ( by positivity : 0 < ( n : ℝ ) ) ), Real.log_le_sub_one_of_pos ( by positivity : 0 < ( n : ℝ ) ), mul_inv_cancel₀ ( by positivity : ( n : ℝ ) ≠ 0 ), show ( n : ℝ ) ≥ 2 by norm_cast ] );
            · exact le_trans ( Real.log_le_sub_one_of_pos ( Real.log_pos ( by norm_cast ) ) ) ( by linarith );
          have h_bounded : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Real.log n ≤ C * (n : ℝ) ^ (ε / 2) := by
            use 2 / ε;
            intro n hn; rw [ div_mul_eq_mul_div, le_div_iff₀ ( by positivity ) ] ; have := Real.log_le_sub_one_of_pos ( by positivity : 0 < ( n : ℝ ) ^ ( ε / 2 ) ) ; rw [ Real.log_rpow ( by positivity ) ] at this; ring_nf at *; nlinarith;
          obtain ⟨ C₁, hC₁ ⟩ := ‹∃ C₁ : ℝ, ∀ n : ℕ, 2 ≤ n → |Real.log ( Real.log n )| ≤ C₁ * Real.log n›
          obtain ⟨ C₂, hC₂ ⟩ := h_bounded
          use C₁ * C₂;
          intro n hn; convert le_trans ( hC₁ n hn ) ( mul_le_mul_of_nonneg_left ( hC₂ n hn ) ( show 0 ≤ C₁ by have := hC₁ 2 ( by norm_num ) ; norm_num at this ; nlinarith [ abs_le.mp this, Real.log_pos one_lt_two ] ) ) using 1 ; ring;
        obtain ⟨ C, hC ⟩ := h_bounded;
        have h_comparison : Summable (fun n : ℕ => if n ≥ 2 then C * (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
          have h_comparison : Summable (fun n : ℕ => if n ≥ 2 then (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
            have h_bound : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) ≤ ε * (n : ℝ) ^ (-1 - ε / 2) := by
              intro n hn
              have h_bound : (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) ≤ ε * (n : ℝ) ^ (-1 - ε) := by
                have h_bound : (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) ≤ ε * (n : ℝ) ^ (-1 - ε) := by
                  have h_mean_val : ∃ c ∈ Set.Ioo (n : ℝ) (n + 1), deriv (fun x => x ^ (-ε)) c = ((n + 1 : ℝ) ^ (-ε) - (n : ℝ) ^ (-ε)) / ((n + 1 : ℝ) - (n : ℝ)) := by
                    have := exists_deriv_eq_slope ( f := fun x => x ^ ( -ε ) ) ( show ( n : ℝ ) < ( n + 1 ) by norm_num );
                    exact this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow ( continuousAt_id ) continuousAt_const <| Or.inl <| by linarith [ hx.1, show ( n : ℝ ) ≥ 2 by norm_cast ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_id ) ( by norm_num ) <| by linarith [ hx.1, show ( n : ℝ ) ≥ 2 by norm_cast ] )
                  obtain ⟨ c, hc₁, hc₂ ⟩ := h_mean_val; norm_num [ show c ≠ 0 by linarith [ hc₁.1, show ( n : ℝ ) ≥ 2 by norm_cast ] ] at hc₂ ⊢;
                  rw [ show ( -1 - ε : ℝ ) = -ε - 1 by ring ];
                  nlinarith [ show ( n : ℝ ) ^ ( -ε - 1 ) ≥ c ^ ( -ε - 1 ) by rw [ ge_iff_le ] ; rw [ Real.rpow_le_rpow_iff_of_neg ] <;> linarith [ hc₁.1, hc₁.2, show ( n : ℝ ) ≥ 2 by norm_cast ] ];
                exact h_bound;
              convert mul_le_mul_of_nonneg_left h_bound ( Real.rpow_nonneg ( Nat.cast_nonneg n ) ( ε / 2 ) ) using 1 ; ring;
              rw [ mul_assoc, ← Real.rpow_add ( by positivity ) ] ; ring
            have h_comparison : Summable (fun n : ℕ => if n ≥ 2 then ε * (n : ℝ) ^ (-1 - ε / 2) else 0) := by
              rw [ ← summable_nat_add_iff 2 ];
              simpa using Summable.mul_left _ <| Real.summable_nat_rpow.2 ( by linarith ) |> Summable.comp_injective <| add_left_injective 2;
            refine' h_comparison.of_nonneg_of_le _ _;
            · intro n; split_ifs <;> first | positivity | exact mul_nonneg ( Real.rpow_nonneg ( Nat.cast_nonneg _ ) _ ) ( sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith ) ;
            · grind;
          convert h_comparison.mul_left C using 2 ; split_ifs <;> ring;
        -- Apply the comparison test with the summable series.
        have h_comparison_test : ∀ n : ℕ, |if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0| ≤ |if n ≥ 2 then C * (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0| := by
          intro n; split_ifs <;> norm_num [ abs_mul ];
          exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( show 0 ≤ C by have := hC 2 ( by norm_num ) ; norm_num at this ; nlinarith [ abs_le.mp this, Real.rpow_pos_of_pos zero_lt_two ( ε / 2 ) ] ), abs_of_nonneg ( show 0 ≤ ( n : ℝ ) ^ ( ε / 2 ) by positivity ) ] ; exact hC n ‹_› ) ( abs_nonneg _ );
        -- Apply the comparison test with the summable series to conclude that the original series is summable.
        have h_comparison_test : Summable (fun n : ℕ => |if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0|) := by
          exact Summable.of_nonneg_of_le ( fun n => abs_nonneg _ ) ( fun n => h_comparison_test n ) ( h_comparison.abs );
        exact h_comparison_test.of_abs;
      · rw [ ← summable_nat_add_iff 2 ];
        -- The series $\sum_{n=2}^{\infty} (n^{-\epsilon} - (n+1)^{-\epsilon})$ is a telescoping series.
        have h_telescoping : Summable (fun n : ℕ => (n + 2 : ℝ) ^ (-ε) - (n + 3 : ℝ) ^ (-ε)) := by
          have h_telescoping : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-ε) - (n + 3 : ℝ) ^ (-ε)) = (2 : ℝ) ^ (-ε) - (N + 2 : ℝ) ^ (-ε) := by
            exact fun N => by induction' N with N ih <;> norm_num [ add_assoc, Finset.sum_range_succ ] at * ; linarith;
          rw [ summable_iff_not_tendsto_nat_atTop_of_nonneg ];
          · exact fun h => absurd ( h.congr h_telescoping ) ( by exact not_tendsto_atTop_of_tendsto_nhds ( by simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) ) );
          · exact fun n => sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> linarith;
        convert h_telescoping.mul_left ( Real.log ε ) using 2 ; norm_num [ add_assoc ];
    have h_sum : ∑' n : ℕ, (if n ≥ 2 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = 2 ^ (-ε) := by
      have h_sum : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (if n ≥ 2 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) Filter.atTop (nhds (2 ^ (-ε))) := by
        have h_sum : ∀ N : ℕ, N ≥ 2 → ∑ n ∈ Finset.range (N + 1), (if n ≥ 2 then ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = 2 ^ (-ε) - (N + 1) ^ (-ε) := by
          intro N hN; induction hN <;> simp_all +decide [ Finset.sum_range_succ ] ; ring;
          rw [ if_pos ( by linarith ) ] ; ring;
        rw [ Filter.tendsto_congr' ( Filter.eventuallyEq_of_mem ( Filter.Ici_mem_atTop 2 ) h_sum ) ];
        simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop );
      refine' HasSum.tsum_eq _;
      rw [ hasSum_iff_tendsto_nat_of_nonneg ];
      · rwa [ ← Filter.tendsto_add_atTop_iff_nat ];
      · intro n; split_ifs <;> first | positivity | exact sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith;
    rw [ h_split, show ( ∑' n : ℕ, if n ≥ 2 then Real.log ε * ( ( n : ℝ ) ^ ( -ε ) - ( n + 1 ) ^ ( -ε ) ) else 0 ) = Real.log ε * ( ∑' n : ℕ, if n ≥ 2 then ( ( n : ℝ ) ^ ( -ε ) - ( n + 1 ) ^ ( -ε ) ) else 0 ) by rw [ ← tsum_mul_left ] ; exact tsum_congr fun n => by split_ifs <;> ring ] ; rw [ h_sum ] ; ring;
  -- By the properties of the Riemann sum and the integral, we know that the difference between the sum and the integral tends to zero.
  have h_diff_zero : Filter.Tendsto (fun ε : ℝ => (∑' n : ℕ, if n ≥ 2 then Real.log (ε * Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) - (-Real.eulerMascheroniConstant)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h_riemann_sum : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), |(∑' n : ℕ, if n ≥ 2 then Real.log (ε * Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) - (-Real.eulerMascheroniConstant)| ≤ (∫ u in Set.Ioc 0 (ε * Real.log 2), |Real.log u * Real.exp (-u)|) + ε * (∑' n : ℕ, if n ≥ 2 then 1 / ((n : ℝ) ^ 2 * Real.log n) else 0) := by
      filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with ε hε using riemann_sum_bound ε hε.1 hε.2.le;
    have h_integral_zero : Filter.Tendsto (fun ε : ℝ => ∫ u in Set.Ioc 0 (ε * Real.log 2), |Real.log u * Real.exp (-u)|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := integral_log_exp_near_zero_tendsto.comp ( show Filter.Tendsto ( fun ε : ℝ => ε * Real.log 2 ) ( nhdsWithin 0 ( Set.Ioi 0 ) ) ( nhdsWithin 0 ( Set.Ioi 0 ) ) from Filter.Tendsto.inf ( Continuous.tendsto' ( by continuity ) _ _ <| by norm_num ) <| Filter.tendsto_principal_principal.mpr <| by intros x hx; exact mul_pos hx.out <| Real.log_pos one_lt_two ) ; aesop;
    exact squeeze_zero_norm' h_riemann_sum ( by simpa using h_integral_zero.add ( Filter.Tendsto.mul ( Filter.tendsto_id.mono_left inf_le_left ) tendsto_const_nhds ) );
  have := h_diff_zero.add ( log_eps_one_minus_rpow_tendsto );
  simpa using this.sub_const ( Real.eulerMascheroniConstant ) |> Filter.Tendsto.congr' ( Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => by rw [ h_decomp x hx ] ; ring )

end
end Erdos696.Mertens
end
