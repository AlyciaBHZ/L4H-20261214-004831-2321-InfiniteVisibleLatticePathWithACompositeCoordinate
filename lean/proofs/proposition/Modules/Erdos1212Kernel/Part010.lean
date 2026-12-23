import Erdos1212Kernel.Part008
import Erdos1212Kernel.Part009
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Erdos1212Kernel.Analytic.MertensIdentity -/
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
The key identification: the Meissel-Mertens value equals γ - H.
-/
theorem meisselMertens_eq_euler_mascheroni_sub_mertensH :
    ∀ M : ℝ, Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      1 / (p : ℝ) - Real.log (Real.log N)) atTop (𝓝 M) →
    M = Real.eulerMascheroniConstant - mertensH_val := by
  -- Let $A(N) = \sum_{p \leq N} \frac{1}{p}$ and $r(n) = A(n) - \log \log n - M$.
  intros M hM
  set A : ℕ → ℝ := fun N => ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (1 / (p : ℝ))
  set r : ℕ → ℝ := fun n => A n - Real.log (Real.log (n : ℝ)) - M;
  -- From the Abel summation result, we have $P(1+ε) = M \cdot 2^{-ε} + \sum r(n) \cdot (n^{-ε} - (n+1)^{-ε}) + \sum (\log \log n) \cdot (n^{-ε} - (n+1)^{-ε})$.
  have h_abel : ∀ ε > 0, primeZetaReal (1 + ε) = M * 2⁻¹ ^ ε + ∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + ∑' n : ℕ, (if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
    intro ε hε_pos
    have h_abel : primeZetaReal (1 + ε) = ∑' n : ℕ, (if n ≥ 2 then A n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
      convert abel_summation_primeZeta ε hε_pos using 1;
    -- Split the sum into three parts: the term involving $M$, the term involving $r(n)$, and the term involving $\log \log n$.
    have h_split : ∑' n : ℕ, (if n ≥ 2 then A n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) = (∑' n : ℕ, (if n ≥ 2 then M * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) + (∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) + (∑' n : ℕ, (if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) := by
      rw [ ← Summable.tsum_add, ← Summable.tsum_add ] ; congr ; ext n ; split_ifs <;> ring;
      · have h_summable : Summable (fun n : ℕ => (if n ≥ 2 then (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) else 0)) := by
          rw [ ← summable_nat_add_iff 2 ];
          -- The series $\sum_{n=2}^{\infty} (n^{-\epsilon} - (n+1)^{-\epsilon})$ is a telescoping series.
          have h_telescoping : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-ε) - ((n + 2 : ℝ) + 1) ^ (-ε)) = (2 : ℝ) ^ (-ε) - ((N + 2 : ℝ) ^ (-ε)) := by
            exact fun N => by induction' N with N ih <;> norm_num [ add_assoc, Finset.sum_range_succ ] at * ; linarith;
          rw [ summable_iff_not_tendsto_nat_atTop_of_nonneg ];
          · norm_num [ h_telescoping ];
            exact not_tendsto_atTop_of_tendsto_nhds ( tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop ( by linarith ) |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) );
          · exact fun n => by rw [ if_pos ( by linarith ) ] ; exact sub_nonneg_of_le ( by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith ) ;
        have h_summable_r : Summable (fun n : ℕ => (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) := by
          have h_bounded : ∃ C, ∀ n ≥ 2, |r n| ≤ C := by
            have := hM.sub_const M;
            exact ⟨ _, fun n hn => le_csSup ( this.abs.bddAbove_range ) ⟨ n, rfl ⟩ ⟩;
          obtain ⟨ C, hC ⟩ := h_bounded;
          have h_summable : Summable (fun n : ℕ => if n ≥ 2 then C * |(n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)| else 0) := by
            convert h_summable.abs.mul_left C using 2 ; aesop;
          -- Since $|r n| \leq C$ for $n \geq 2$, we can apply the comparison test.
          have h_comparison : ∀ n ≥ 2, |r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| ≤ C * |(n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)| := by
            exact fun n hn => by rw [ abs_mul ] ; exact mul_le_mul_of_nonneg_right ( hC n hn ) ( abs_nonneg _ ) ;
          have h_comparison : Summable (fun n : ℕ => if n ≥ 2 then |r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| else 0) := by
            exact Summable.of_nonneg_of_le ( fun n => by split_ifs <;> positivity ) ( fun n => by split_ifs <;> first | positivity | exact h_comparison n ‹_› ) h_summable;
          exact Summable.of_norm <| by convert h_comparison using 1; ext n; split_ifs <;> norm_num;
        exact Summable.add ( by simpa [ mul_sub ] using h_summable.mul_left M ) h_summable_r;
      · -- We'll use the fact that if the series $\sum_{n=2}^{\infty} a_n$ converges absolutely, then the series $\sum_{n=2}^{\infty} |a_n|$ also converges.
        have h_abs_conv : Summable (fun n : ℕ => if n ≥ 2 then |Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| else 0) := by
          -- We'll use the fact that if the series $\sum_{n=2}^{\infty} a_n$ converges absolutely, then the series $\sum_{n=2}^{\infty} |a_n|$ also converges. Hence, we need to show that $\sum_{n=2}^{\infty} |\log \log n \cdot (n^{-\epsilon} - (n+1)^{-\epsilon})|$ converges.
          have h_abs_conv : Summable (fun n : ℕ => if n ≥ 2 then |Real.log (Real.log (n : ℝ))| * (n : ℝ) ^ (-ε - 1) else 0) := by
            -- We'll use the fact that |log log n| grows slower than any polynomial function.
            have h_log_log_growth : ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → |Real.log (Real.log (n : ℝ))| ≤ C * (n : ℝ) ^ (ε / 2) := by
              have h_log_log_growth : ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → |Real.log (Real.log (n : ℝ))| ≤ C * (n : ℝ) ^ (ε / 2) := by
                have h_log_log_growth_aux : Filter.Tendsto (fun n : ℕ => |Real.log (Real.log (n : ℝ))| / (n : ℝ) ^ (ε / 2)) Filter.atTop (nhds 0) := by
                  -- We can use the fact that $|\log \log n| \leq \log n$ for all $n \geq 2$.
                  have h_log_log_bound : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / (n : ℝ) ^ (ε / 2)) Filter.atTop (nhds 0) := by
                    -- We can use the fact that $\frac{\log \log n}{n^{\epsilon/2}}$ tends to $0$ as $n$ tends to infinity.
                    have h_log_log_div_n_eps : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (ε / 2)) Filter.atTop (nhds 0) := by
                      -- Let $y = \log x$, therefore the expression becomes $\frac{y}{e^{y \cdot \frac{\epsilon}{2}}}$.
                      suffices h_log : Filter.Tendsto (fun y : ℝ => y / Real.exp (y * (ε / 2))) Filter.atTop (nhds 0) by
                        have := h_log.comp ( Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop );
                        refine this.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with n hn; simp +decide [ Real.rpow_def_of_pos ( Nat.cast_pos.mpr hn ), mul_comm ] );
                      -- Let $z = y \cdot \frac{\epsilon}{2}$, therefore the expression becomes $\frac{2z}{\epsilon e^z}$.
                      suffices h_z : Filter.Tendsto (fun z : ℝ => 2 * z / (ε * Real.exp z)) Filter.atTop (nhds 0) by
                        convert h_z.comp ( Filter.tendsto_id.atTop_mul_const ( show 0 < ε / 2 by positivity ) ) using 2 ; norm_num ; ring;
                        norm_num [ mul_assoc, mul_comm ε, hε_pos.ne' ];
                      -- We can factor out the value $2 / \epsilon$ from the limit.
                      suffices h_factor : Filter.Tendsto (fun z : ℝ => z / Real.exp z) Filter.atTop (nhds 0) by
                        convert h_factor.const_mul ( 2 / ε ) using 2 <;> ring;
                      simpa [ Real.exp_neg ] using! Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1;
                    refine' squeeze_zero_norm' _ h_log_log_div_n_eps;
                    filter_upwards [ Filter.eventually_gt_atTop 2 ] with n hn using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.log_nonneg <| show 1 ≤ Real.log n from by rw [ Real.le_log_iff_exp_le <| by positivity ] ; exact Real.exp_one_lt_d9.le.trans <| by norm_num; linarith [ show ( n : ℝ ) ≥ 3 by norm_cast ] ) <| by positivity ) ] ; exact div_le_div_of_nonneg_right ( le_trans ( Real.log_le_sub_one_of_pos <| Real.log_pos <| by norm_cast; linarith ) <| by norm_num ) <| by positivity;
                  exact tendsto_zero_iff_norm_tendsto_zero.mpr ( by simpa [ abs_div, abs_of_nonneg ( Real.rpow_nonneg ( Nat.cast_nonneg _ ) _ ) ] using h_log_log_bound.norm )
                have := h_log_log_growth_aux.bddAbove_range;
                exact ⟨ this.choose, fun n hn => by rw [ ← div_le_iff₀ ( by positivity ) ] ; exact this.choose_spec ⟨ n, rfl ⟩ ⟩;
              exact h_log_log_growth;
            obtain ⟨ C, hC ⟩ := h_log_log_growth;
            -- Using the bound from hC, we can show that the series is dominated by a convergent p-series.
            have h_dominate : ∀ n : ℕ, n ≥ 2 → |Real.log (Real.log (n : ℝ))| * (n : ℝ) ^ (-ε - 1) ≤ C * (n : ℝ) ^ (-ε / 2 - 1) := by
              intro n hn; convert mul_le_mul_of_nonneg_right ( hC n hn ) ( Real.rpow_nonneg ( Nat.cast_nonneg n ) ( -ε - 1 ) ) using 1 ; rw [ mul_assoc, ← Real.rpow_add ( by positivity ) ] ; ring;
            rw [ ← summable_nat_add_iff 2 ];
            exact Summable.of_nonneg_of_le ( fun n => by positivity ) ( fun n => by simpa using h_dominate ( n + 2 ) ( by linarith ) ) ( Summable.mul_left _ <| by simpa using summable_nat_add_iff 2 |>.2 <| Real.summable_nat_rpow.2 <| by linarith );
          -- We'll use the fact that $|n^{-\epsilon} - (n+1)^{-\epsilon}| \leq \epsilon n^{-\epsilon-1}$ for all $n \geq 2$.
          have h_bound : ∀ n : ℕ, n ≥ 2 → |(n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)| ≤ ε * (n : ℝ) ^ (-ε - 1) := by
            -- We'll use the mean value theorem to bound the difference.
            intros n hn
            have h_mean_value : ∃ c ∈ Set.Ioo (n : ℝ) (n + 1), (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) = ε * c ^ (-ε - 1) := by
              have := exists_deriv_eq_slope ( f := fun x => x ^ ( -ε ) ) ( show ( n : ℝ ) < ( n + 1 ) by norm_num );
              norm_num +zetaDelta at *;
              exact this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow ( continuousAt_id ) continuousAt_const <| Or.inl <| by linarith [ hx.1, show ( n : ℝ ) ≥ 2 by norm_cast ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_id ) ( by norm_num ) <| by linarith [ hx.1, show ( n : ℝ ) ≥ 2 by norm_cast ] ) |> fun ⟨ c, hc₁, hc₂ ⟩ => ⟨ c, hc₁, by norm_num [ show c ≠ 0 by linarith ] at *; linarith ⟩;
            obtain ⟨ c, hc₁, hc₂ ⟩ := h_mean_value; rw [ hc₂, abs_mul, abs_of_nonneg hε_pos.le ] ;
            rw [ abs_of_nonneg ( Real.rpow_nonneg ( by linarith [ hc₁.1 ] ) _ ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> linarith [ hc₁.1, hc₁.2, show ( n : ℝ ) ≥ 2 by norm_cast ] ) hε_pos.le;
          refine' .of_nonneg_of_le ( fun n => _ ) ( fun n => _ ) ( h_abs_conv.mul_left ε );
          · positivity;
          · split_ifs <;> simp_all +decide [ abs_mul, mul_assoc, mul_comm, mul_left_comm ];
            simpa only [ mul_assoc ] using mul_le_mul_of_nonneg_right ( h_bound n ‹_› ) ( abs_nonneg _ );
        -- Since the absolute value of the series is summable, the original series must also be summable.
        have h_summable : Summable (fun n : ℕ => if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) := by
          have := h_abs_conv
          rw [ ← summable_nat_add_iff 2 ] at *;
          exact Summable.of_norm <| by simpa using this;
        convert h_summable using 1;
      · rw [ ← summable_nat_add_iff 2 ];
        -- The series $\sum_{n=2}^{\infty} \left( \frac{1}{n^{\epsilon}} - \frac{1}{(n+1)^{\epsilon}} \right)$ is a telescoping series.
        have h_telescoping : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ (-ε) - ((n + 2 : ℝ) + 1) ^ (-ε))) := by
          have h_telescoping : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-ε) - ((n + 2 : ℝ) + 1) ^ (-ε)) = (2 : ℝ) ^ (-ε) - ((N + 2 : ℝ) ^ (-ε)) := by
            exact fun N => by induction' N with N ih <;> norm_num [ add_assoc, Finset.sum_range_succ ] at * ; linarith;
          rw [ summable_iff_not_tendsto_nat_atTop_of_nonneg ];
          · exact fun h => absurd ( h.congr h_telescoping ) ( by exact not_tendsto_atTop_of_tendsto_nhds ( by simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) ) );
          · exact fun n => sub_nonneg_of_le <| by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> linarith;
        simpa using h_telescoping.mul_left M;
      · have h_bounded : ∃ C, ∀ n ≥ 2, |r n| ≤ C := by
          have := hM.sub_const M;
          exact ⟨ _, fun n hn => le_csSup ( this.abs.bddAbove_range ) ⟨ n, rfl ⟩ ⟩;
        have h_summable : Summable (fun n : ℕ => if n ≥ 2 then (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) else 0) := by
          rw [ ← summable_nat_add_iff 2 ];
          -- The series $\sum_{n=2}^{\infty} (n^{-\epsilon} - (n+1)^{-\epsilon})$ is a telescoping series.
          have h_telescoping : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-ε) - ((n + 2 : ℝ) + 1) ^ (-ε)) = (2 : ℝ) ^ (-ε) - ((N + 2 : ℝ) ^ (-ε)) := by
            exact fun N => by induction' N with N ih <;> norm_num [ add_assoc, Finset.sum_range_succ ] at * ; linarith;
          rw [ summable_iff_not_tendsto_nat_atTop_of_nonneg ];
          · norm_num [ h_telescoping ];
            exact not_tendsto_atTop_of_tendsto_nhds ( tendsto_const_nhds.sub ( by simpa using! tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop ) );
          · exact fun n => by rw [ if_pos ( by linarith ) ] ; exact sub_nonneg_of_le ( by rw [ Real.rpow_le_rpow_iff_of_neg ] <;> norm_num <;> linarith ) ;
        obtain ⟨ C, hC ⟩ := h_bounded;
        have h_summable : Summable (fun n : ℕ => if n ≥ 2 then C * |(n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)| else 0) := by
          convert h_summable.abs.mul_left C using 2 ; aesop;
        -- Since $|r n| \leq C$ for $n \geq 2$, we can apply the comparison test.
        have h_comparison : ∀ n ≥ 2, |r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| ≤ C * |(n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)| := by
          exact fun n hn => by rw [ abs_mul ] ; exact mul_le_mul_of_nonneg_right ( hC n hn ) ( abs_nonneg _ ) ;
        have h_comparison : Summable (fun n : ℕ => if n ≥ 2 then |r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε))| else 0) := by
          exact Summable.of_nonneg_of_le ( fun n => by split_ifs <;> positivity ) ( fun n => by split_ifs <;> first | positivity | exact h_comparison n ‹_› ) h_summable;
        exact Summable.of_norm <| by convert h_comparison using 1; ext n; split_ifs <;> norm_num;
    -- Evaluate the sum $\sum_{n=2}^{\infty} (n^{-\epsilon} - (n+1)^{-\epsilon})$.
    have h_sum : ∑' n : ℕ, (if n ≥ 2 then (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) else 0) = 2⁻¹ ^ ε := by
      have h_sum : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (if n ≥ 2 then (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) else 0)) Filter.atTop (nhds (2⁻¹ ^ ε)) := by
        have h_sum : ∀ N : ℕ, N ≥ 2 → ∑ n ∈ Finset.range (N + 1), (if n ≥ 2 then (n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε) else 0) = 2⁻¹ ^ ε - ((N + 1) : ℝ) ^ (-ε) := by
          intro N hN; induction hN <;> simp_all +decide [ Finset.sum_range_succ ] ; ring;
          · norm_num [ Real.rpow_neg, Real.div_rpow ];
          · rw [ if_pos ( by linarith ) ] ; ring;
        rw [ Filter.tendsto_congr' ( Filter.eventuallyEq_of_mem ( Filter.Ici_mem_atTop 2 ) h_sum ) ];
        simpa using tendsto_const_nhds.sub ( tendsto_rpow_neg_atTop hε_pos |> Filter.Tendsto.comp <| Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop );
      refine' HasSum.tsum_eq _;
      rw [ hasSum_iff_tendsto_nat_of_nonneg ];
      · rwa [ ← Filter.tendsto_add_atTop_iff_nat ];
      · intro n; split_ifs <;> first | positivity | rw [ Real.rpow_neg ( by positivity ), Real.rpow_neg ( by positivity ) ] ; exact sub_nonneg_of_le <| inv_anti₀ ( by positivity ) <| Real.rpow_le_rpow ( by positivity ) ( by linarith ) <| by positivity;
    rw [ ← h_sum, ← tsum_mul_left ] ; aesop;
  -- From the abelian theorem, we have $\sum r(n) \cdot (n^{-ε} - (n+1)^{-ε}) \to 0$ as $\epsilon \to 0+$.
  have h_abelian : Filter.Tendsto (fun ε : ℝ => ∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    -- Since $r(n)$ is bounded and converges to $0$, we can apply the abelian theorem.
    have hr_bdd : ∃ C, ∀ n, |r n| ≤ C := by
      have := hM.sub_const M;
      exact ⟨ _, fun n => le_csSup ( this.abs.bddAbove_range ) ⟨ n, rfl ⟩ ⟩
    have hr_lim : Filter.Tendsto r Filter.atTop (nhds 0) := by
      convert hM.sub_const M using 2 ; ring!
    exact abelian_theorem_bounded_convergent r hr_bdd hr_lim;
  -- From the loglog_dirichlet_sum_tendsto, we have $\sum (\log \log n) \cdot (n^{-ε} - (n+1)^{-ε}) + \log ε \to -\gamma$ as $\epsilon \to 0+$.
  have h_loglog : Filter.Tendsto (fun ε : ℝ => ∑' n : ℕ, (if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.eulerMascheroniConstant)) := by
    convert loglog_dirichlet_sum_tendsto using 1;
  -- From the primeZeta_plus_log_tendsto, we have $P(1+ε) + \log ε \to -mertensH_val$ as $\epsilon \to 0+$.
  have h_primeZeta : Filter.Tendsto (fun ε : ℝ => primeZetaReal (1 + ε) + Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-mertensH_val)) := by
    convert primeZeta_plus_log_tendsto.comp ( show Filter.Tendsto ( fun ε : ℝ => 1 + ε ) ( nhdsWithin 0 ( Set.Ioi 0 ) ) ( nhdsWithin 1 ( Set.Ioi 1 ) ) from ?_ ) using 2;
    · norm_num;
    · rw [ Metric.tendsto_nhdsWithin_nhdsWithin ] ; aesop;
  -- By combining the results from h_abel, h_abelian, and h_loglog, we get:
  have h_combined : Filter.Tendsto (fun ε : ℝ => M * 2⁻¹ ^ ε + (∑' n : ℕ, (if n ≥ 2 then r n * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0)) + (∑' n : ℕ, (if n ≥ 2 then Real.log (Real.log (n : ℝ)) * ((n : ℝ) ^ (-ε) - ((n : ℝ) + 1) ^ (-ε)) else 0) + Real.log ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-mertensH_val)) := by
    exact h_primeZeta.congr' ( Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => by rw [ h_abel x hx ] ; ring );
  have := tendsto_nhds_unique h_combined ( Filter.Tendsto.add ( Filter.Tendsto.add ( tendsto_const_nhds.mul ( tendsto_const_nhds.rpow ( Filter.tendsto_id.mono_left inf_le_left ) ( by norm_num ) ) ) h_abelian ) h_loglog ) ; norm_num at this ; linarith;

end
end Erdos696.Mertens
end

/- Erdos1212Kernel.Analytic.MertensFinal -/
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

/-! ### Definitions -/

/-- The product of `(1 - 1/p)` over primes `p ≤ N`. -/
def mertensProd (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- The sum of `1/p` over primes `p ≤ N`. -/
def primeReciprocalSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, 1 / (p : ℝ)

/-- The "tail" terms: for each prime `p ≤ N`, the sum `∑_{k≥2} 1/(k·p^k)`.
This is `log(1/(1-1/p)) - 1/p`. -/
def mertensTail (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    (Real.log (1 / (1 - 1 / (p : ℝ))) - 1 / (p : ℝ))

/-- Mertens' value H = lim_{N→∞} mertensTail N. -/
def mertensH' : ℝ := ∑' (p : Nat.Primes), (Real.log (1 / (1 - 1 / (p : ℝ))) - 1 / (p : ℝ))

/-! ### Key lemma: relating log of product to sums -/

/-
For a prime p ≥ 2, we have 0 < 1 - 1/p < 1 and 1 - 1/p > 0.
-/
lemma one_sub_inv_prime_pos (p : ℕ) (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  exact sub_pos_of_lt ( by simpa using inv_lt_one_of_one_lt₀ ( Nat.one_lt_cast.mpr hp.one_lt ) )

/-
The log of the product equals the sum of logs.
-/
lemma log_mertensProd (N : ℕ) :
    Real.log (mertensProd N) =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (1 - 1 / (p : ℝ)) := by
  rw [ mertensProd, Real.log_prod ];
  exact fun p hp => ne_of_gt <| one_sub_inv_prime_pos p <| Finset.mem_filter.mp hp |>.2

/-
Decompose log(1-1/p) = -1/p + (log(1/(1-1/p)) - 1/p) but with different sign.
-/
lemma log_mertensProd_eq (N : ℕ) :
    Real.log (mertensProd N) = -(primeReciprocalSum N) - mertensTail N := by
  unfold mertensProd primeReciprocalSum mertensTail;
  rw [ Real.log_prod ];
  · simp +zetaDelta at *;
    ring;
  · exact fun x hx => sub_ne_zero_of_ne <| by aesop;

/-! ### The tail converges -/

/-
The tail mertensTail N converges to mertensH' as N → ∞.
-/
lemma mertensTail_tendsto :
    Tendsto mertensTail atTop (𝓝 mertensH') := by
  -- We'll use the fact that mertensTail N is a partial sum of a convergent series.
  have h_series : Summable (fun p : Nat.Primes => (Real.log (1 / (1 - 1 / (p : ℝ))) - 1 / (p : ℝ))) := by
    -- We'll use the fact that $\log(1 + x) \leq x$ for $0 < x < 1$ to bound the terms of the series.
    have h_log_bound : ∀ p : Nat.Primes, Real.log (1 + (1 / ((p : ℝ) - 1))) - 1 / (p : ℝ) ≤ 1 / ((p : ℝ) * (p - 1)) := by
      -- Using the inequality $\log(1 + x) \leq x$ for $x > -1$, we get $\log(1 + 1/(p-1)) \leq 1/(p-1)$.
      have h_log_le : ∀ p : Nat.Primes, Real.log (1 + 1 / ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) := by
        exact fun p => le_trans ( Real.log_le_sub_one_of_pos ( by exact add_pos zero_lt_one ( one_div_pos.mpr ( sub_pos.mpr ( Nat.one_lt_cast.mpr p.prop.one_lt ) ) ) ) ) ( by norm_num );
      intro p; convert sub_le_sub ( h_log_le p ) le_rfl using 1 ; rw [ div_sub_div ] <;> ring <;> nlinarith [ show ( p : ℝ ) ≥ 2 by exact_mod_cast p.2.two_le ] ;
    -- Since $\sum_{p \text{ prime}} \frac{1}{p(p-1)}$ converges, we can apply the comparison test.
    have h_summable : Summable (fun p : Nat.Primes => 1 / ((p : ℝ) * (p - 1))) := by
      -- We can compare our series with the convergent p-series $\sum_{p \text{ prime}} \frac{1}{p^2}$.
      have h_comparison : ∀ p : Nat.Primes, 1 / ((p : ℝ) * (p - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
        intro p; rw [ div_le_div_iff₀ ] <;> nlinarith [ show ( p : ℝ ) ≥ 2 by exact_mod_cast p.2.two_le ] ;
      exact Summable.of_nonneg_of_le ( fun p => one_div_nonneg.mpr <| mul_nonneg ( Nat.cast_nonneg _ ) <| sub_nonneg.mpr <| Nat.one_le_cast.mpr p.2.pos ) ( fun p => h_comparison p ) <| Summable.mul_left _ <| by simpa using! Summable.subtype ( Real.summable_one_div_nat_pow.2 one_lt_two ) _;
    refine' .of_nonneg_of_le ( fun p => _ ) ( fun p => _ ) h_summable;
    · rcases p with ⟨ p, hp ⟩ ; norm_num [ hp.ne_zero ];
      exact le_trans ( by norm_num ) ( neg_le_neg ( Real.log_le_sub_one_of_pos ( sub_pos.mpr <| inv_lt_one_of_one_lt₀ <| Nat.one_lt_cast.mpr hp.one_lt ) ) );
    · convert h_log_bound p using 1 ; ring;
      rw [ show ( 1 - ( p : ℝ ) ⁻¹ ) = ( p - 1 : ℝ ) / p by rw [ sub_div, inv_eq_one_div, div_self ( Nat.cast_ne_zero.mpr p.2.ne_zero ) ] ] ; norm_num ; ring;
      exact congrArg Real.log ( by linarith [ inv_mul_cancel₀ ( show ( -1 + p : ℝ ) ≠ 0 from by linarith [ show ( p : ℝ ) ≥ 2 by exact_mod_cast p.2.two_le ] ) ] );
  let J (N : ℕ) := (Finset.range (N+1)).subtype Nat.Prime
  have ht : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b.sup Subtype.val, ?_⟩
    intro N hn p hp
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (f := Subtype.val) hp).trans hn)))
  refine (h_series.hasSum.comp ht).congr' (Eventually.of_forall fun N => ?_)
  exact Finset.sum_subtype_eq_sum_filter (s := Finset.range (N+1)) (p := Nat.Prime)
    (fun p : ℕ => Real.log (1 / (1 - 1 / (p : ℝ))) - 1 / (p : ℝ))

/-! ### Mertens' second theorem -/

/-- **Mertens' second theorem**: The sum of prime reciprocals up to N
satisfies ∑_{p≤N} 1/p - log(log N) → M, where M is the Meissel–Mertens value. -/
def meisselMertensConstant : ℝ := eulerMascheroniConstant - mertensH'

/-- The remaining deep step: identifying the limit of ∑ 1/p - log log N as γ - H.
From `prime_reciprocal_sum_convergence`, we know convergence to SOME limit M.
The identification M = γ - H requires connecting the Euler product to the
harmonic series / Euler-Mascheroni value. -/
lemma mertens_second_theorem :
    Tendsto (fun N : ℕ => primeReciprocalSum N - Real.log (Real.log N))
      atTop (𝓝 meisselMertensConstant) := by
  obtain ⟨M, hM⟩ := prime_reciprocal_sum_convergence
  have hM_eq : M = eulerMascheroniConstant - mertensH' := by
    exact meisselMertens_eq_euler_mascheroni_sub_mertensH M hM
  rw [show meisselMertensConstant = M from by rw [hM_eq]; rfl]
  exact hM

/-! ### Main theorem: Mertens' third theorem (Equation 15) -/

/-
**Equation 15 (Mertens, 1874).** Mertens' third theorem:
the product `∏_{p ≤ N} (1 - 1/p)` is asymptotic to `e^{-γ} / ln N`,
where `γ` is the Euler–Mascheroni value. Equivalently,
`∏_{p ≤ N} (1 - 1/p) · ln N → e^{-γ}` as `N → ∞`.
-/
theorem mertens_equation_15 :
    Tendsto (fun N : ℕ => mertensProd N * Real.log N)
      atTop (𝓝 (Real.exp (-eulerMascheroniConstant))) := by
  -- From `log_mertensProd_eq`, we have:
  have h_log_prod : Filter.Tendsto (fun N : ℕ => Real.log (mertensProd N) + Real.log (Real.log N)) Filter.atTop (nhds (-eulerMascheroniConstant)) := by
    have := mertens_second_theorem;
    convert Filter.Tendsto.add ( this.neg ) ( mertensTail_tendsto.neg ) using 2 <;> norm_num [ log_mertensProd_eq ] ; ring!;
    unfold meisselMertensConstant; ring;
  convert h_log_prod.exp.congr' _ using 2;
  · rw [ Real.exp_eq_exp_ℝ ];
  · filter_upwards [ Filter.eventually_gt_atTop 1 ] with N hN;
    rw [ ← Real.exp_eq_exp_ℝ, Real.exp_add, Real.exp_log, Real.exp_log ] <;> norm_cast;
    · exact Real.log_pos <| Nat.one_lt_cast.mpr hN;
    · exact Finset.prod_pos fun p hp => one_sub_inv_prime_pos p <| Finset.mem_filter.mp hp |>.2

end
end Erdos696.Mertens
end

/- Erdos1212Kernel.Analytic.BrunTitchmarsh -/
section

end

/- Erdos1212Kernel.IwaniecBuchstabAdjointKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-!
# de Bruijn's adjoint kernel for the Buchstab limit

This is the purely analytic normalization used in de Bruijn 1950, Section 4.
The definition below is an integration-by-parts normal form of

`phi(x) = integral 0..x ((exp (-t) - 1) / t) dt`.

It avoids assigning an artificial value to the removable singularity at zero,
while retaining the exact derivative and limit required by the paper.
-/

def deBruijnLogDensity (t : Real) : Real :=
  Real.log t * Real.exp (-t)

def deBruijnPhi (x : Real) : Real :=
  Real.exp (-x) * Real.log x +
    (∫ t in (0 : Real)..x, deBruijnLogDensity t) - Real.log x

def deBruijnAdjointPrimitive (x : Real) : Real :=
  x * Real.exp (deBruijnPhi x)

theorem tendsto_exp_neg_mul_log_atTop :
    Tendsto (fun x : Real => Real.exp (-x) * Real.log x)
      atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun x : Real => x * Real.exp (-x)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : Real)] with x hx
    have hxPos : 0 < x := zero_lt_one.trans_le hx
    have hlogNonneg : 0 ≤ Real.log x := Real.log_nonneg hx
    have hlogLe : Real.log x ≤ x :=
      (Real.log_le_sub_one_of_pos hxPos).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) hlogNonneg)]
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hlogLe (Real.exp_nonneg (-x)))
  · simpa [pow_one, mul_comm] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)

theorem tendsto_deBruijnLogDensity_intervalIntegral :
    Tendsto (fun x : Real => ∫ t in (0 : Real)..x, deBruijnLogDensity t)
      atTop (nhds (-Real.eulerMascheroniConstant)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (f := deBruijnLogDensity)
    (0 : Real) (by
      simpa [deBruijnLogDensity] using!
        Erdos696.Mertens.integrable_log_mul_exp_neg)
    tendsto_id
  simpa [deBruijnLogDensity, Erdos696.Mertens.gamma_integral] using h

/-- de Bruijn 1950, the limit immediately before the last display in Section 4. -/
theorem tendsto_deBruijnPhi_add_log :
    Tendsto (fun x : Real => deBruijnPhi x + Real.log x)
      atTop (nhds (-Real.eulerMascheroniConstant)) := by
  have h := tendsto_exp_neg_mul_log_atTop.add
    tendsto_deBruijnLogDensity_intervalIntegral
  convert h using 1
  · ext x
    simp [deBruijnPhi]
  · ring

/-- The adjoint primitive tends to the Buchstab normalization fixedValue. -/
theorem tendsto_deBruijnAdjointPrimitive :
    Tendsto deBruijnAdjointPrimitive atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h : Tendsto
      (fun x : Real => Real.exp (deBruijnPhi x + Real.log x)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      tendsto_deBruijnPhi_add_log
  exact Filter.Tendsto.congr' (by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    show Real.exp (deBruijnPhi x + Real.log x) =
      deBruijnAdjointPrimitive x
    rw [deBruijnAdjointPrimitive, Real.exp_add, Real.exp_log hx]
    ring) h

theorem deBruijnPhi_hasDerivAt
    {x : Real} (hx : 0 < x) :
    HasDerivAt deBruijnPhi ((Real.exp (-x) - 1) / x) x := by
  have hdensityContinuous : ContinuousAt deBruijnLogDensity x := by
    unfold deBruijnLogDensity
    exact (Real.continuousAt_log hx.ne').mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg))
  have hdensityContinuousOn :
      ContinuousOn deBruijnLogDensity (Set.Ioi (0 : Real)) := by
    intro t ht
    unfold deBruijnLogDensity
    exact ((Real.continuousAt_log ht.ne').mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg))).continuousWithinAt
  have hdensityInterval :
      IntervalIntegrable deBruijnLogDensity volume (0 : Real) x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    have hglobal : IntegrableOn deBruijnLogDensity (Set.Ioi (0 : Real)) := by
      simpa [deBruijnLogDensity] using!
        Erdos696.Mertens.integrable_log_mul_exp_neg
    exact hglobal.mono_set Set.Ioc_subset_Ioi_self
  have hintegral : HasDerivAt
      (fun u : Real => ∫ t in (0 : Real)..u, deBruijnLogDensity t)
      (deBruijnLogDensity x) x :=
    intervalIntegral.integral_hasDerivAt_right hdensityInterval
      (hdensityContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      hdensityContinuous
  have hexpNeg : HasDerivAt (fun u : Real => Real.exp (-u))
      (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have hlog := Real.hasDerivAt_log hx.ne'
  have hraw := (hexpNeg.mul hlog).add hintegral |>.sub hlog
  unfold deBruijnPhi
  refine hraw.congr_deriv ?_
  unfold deBruijnLogDensity
  field_simp [hx.ne']
  ring

/-- The integrand in de Bruijn's value `h(0)` is an exact derivative. -/
theorem deBruijnAdjointPrimitive_hasDerivAt
    {x : Real} (hx : 0 < x) :
    HasDerivAt deBruijnAdjointPrimitive
      (Real.exp (-x + deBruijnPhi x)) x := by
  have hphi := deBruijnPhi_hasDerivAt hx
  have hraw := (hasDerivAt_id x).mul hphi.exp
  unfold deBruijnAdjointPrimitive
  refine hraw.congr_deriv ?_
  rw [Real.exp_add]
  simp only [id_eq]
  field_simp [hx.ne']
  ring

theorem tendsto_deBruijnLogDensity_intervalIntegral_nhdsGT_zero :
    Tendsto (fun x : Real => ∫ t in (0 : Real)..x, deBruijnLogDensity t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let bound := fun x : Real =>
    ∫ t in Set.Ioc 0 x, |Real.log t * Real.exp (-t)|
  refine squeeze_zero_norm' (a := bound) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := deBruijnLogDensity) hx.le
    simpa [bound, deBruijnLogDensity,
      intervalIntegral.integral_of_le hx.le, Real.norm_eq_abs] using hnorm
  · exact Erdos696.Mertens.integral_log_exp_near_zero_tendsto

theorem tendsto_deBruijnExpNeg_mul_log_nhdsGT_zero :
    Tendsto (fun x : Real => Real.exp (-x) * Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hlog := Real.tendsto_log_nhdsGT_zero
  have hneg : Tendsto (fun x : Real => -x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Tendsto (fun x : Real => x) (nhds (0 : Real)) (nhds 0) :=
      tendsto_id
    simpa using! (hid.mono_left inf_le_left).neg
  have hexp : Tendsto (fun x : Real => Real.exp (-x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using! Real.continuous_exp.continuousAt.tendsto.comp hneg
  have hprod := hlog.atBot_mul_pos zero_lt_one hexp
  exact hprod.congr' (by
    filter_upwards with x
    ring)

theorem tendsto_deBruijnAdjointPrimitive_nhdsGT_zero :
    Tendsto deBruijnAdjointPrimitive
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsum : Tendsto
      (fun x : Real => deBruijnPhi x + Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
    have h := Tendsto.atBot_add
      tendsto_deBruijnExpNeg_mul_log_nhdsGT_zero
      tendsto_deBruijnLogDensity_intervalIntegral_nhdsGT_zero
    convert h using 1
    ext x
    simp [deBruijnPhi]
  have hexp := Real.tendsto_exp_atBot.comp hsum
  exact Filter.Tendsto.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    show Real.exp (deBruijnPhi x + Real.log x) =
      deBruijnAdjointPrimitive x
    rw [deBruijnAdjointPrimitive, Real.exp_add, Real.exp_log hx]
    ring) hexp

theorem deBruijnAdjointPrimitive_continuousWithinAt_zero :
    ContinuousWithinAt deBruijnAdjointPrimitive (Set.Ici 0) 0 := by
  have hright : ContinuousWithinAt deBruijnAdjointPrimitive (Set.Ioi 0) 0 := by
    unfold ContinuousWithinAt
    simpa [deBruijnAdjointPrimitive] using
      tendsto_deBruijnAdjointPrimitive_nhdsGT_zero
  have hset : Set.Ici (0 : Real) = Set.insert 0 (Set.Ioi 0) := by
    ext x
    change 0 ≤ x ↔ x = 0 ∨ 0 < x
    constructor
    · intro hx
      rcases hx.eq_or_lt with heq | hlt
      · exact Or.inl heq.symm
      · exact Or.inr hlt
    · rintro (rfl | hx)
      · exact le_rfl
      · exact hx.le
  rw [hset]
  exact continuousWithinAt_insert_self.mpr hright

/-- de Bruijn 1950, Section 4: the value of the adjoint kernel at zero. -/
theorem integral_deBruijnAdjointKernel :
    (∫ x in Set.Ioi (0 : Real),
        Real.exp (-x + deBruijnPhi x)) =
      Real.exp (-Real.eulerMascheroniConstant) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    deBruijnAdjointPrimitive_continuousWithinAt_zero
    (fun x hx => deBruijnAdjointPrimitive_hasDerivAt hx)
    (fun _x _hx => (Real.exp_pos _).le)
    tendsto_deBruijnAdjointPrimitive
  simpa [deBruijnAdjointPrimitive] using h

theorem integrableOn_deBruijnAdjointKernel :
    IntegrableOn (fun x : Real => Real.exp (-x + deBruijnPhi x))
      (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    deBruijnAdjointPrimitive_continuousWithinAt_zero
    (fun x hx => deBruijnAdjointPrimitive_hasDerivAt hx)
    (fun _x _hx => (Real.exp_pos _).le)
    tendsto_deBruijnAdjointPrimitive

theorem deBruijnAdjointPrimitive_monotoneOn :
    MonotoneOn deBruijnAdjointPrimitive (Set.Ici 0) := by
  have hcontinuous : ContinuousOn deBruijnAdjointPrimitive (Set.Ici 0) := by
    intro x hx
    have hx' : 0 ≤ x := hx
    rcases hx'.eq_or_lt with heq | hpos
    · subst x
      exact deBruijnAdjointPrimitive_continuousWithinAt_zero
    · exact (deBruijnAdjointPrimitive_hasDerivAt hpos).continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : Real)) hcontinuous
  · intro x hx
    have hpos : 0 < x := by simpa using hx
    exact (deBruijnAdjointPrimitive_hasDerivAt hpos).differentiableAt.differentiableWithinAt
  · intro x hx
    have hpos : 0 < x := by simpa using hx
    rw [(deBruijnAdjointPrimitive_hasDerivAt hpos).deriv]
    exact (Real.exp_pos _).le

theorem deBruijnAdjointPrimitive_le_limit
    {x : Real} (hx : 0 ≤ x) :
    deBruijnAdjointPrimitive x ≤
      Real.exp (-Real.eulerMascheroniConstant) := by
  apply ge_of_tendsto tendsto_deBruijnAdjointPrimitive
  filter_upwards [eventually_ge_atTop x] with y hy
  exact deBruijnAdjointPrimitive_monotoneOn hx (hx.trans hy) hy

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecBuchstabAdjointFamily -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory


def deBruijnAdjointFunction (u : Real) : Real :=
  ∫ x in Set.Ioi (0 : Real),
    Real.exp (-u * x) * Real.exp (-x + deBruijnPhi x)

def deBruijnAdjointMoment (u : Real) (x : Real) : Real :=
  x * Real.exp (-u * x + deBruijnPhi x)

theorem integrableOn_deBruijnAdjointFunction_integrand
    {u : Real} (hu : 0 ≤ u) :
    IntegrableOn
      (fun x : Real =>
        Real.exp (-u * x) * Real.exp (-x + deBruijnPhi x))
      (Set.Ioi 0) := by
  have hkernel := integrableOn_deBruijnAdjointKernel
  apply hkernel.mono'
  · have hexp : AEStronglyMeasurable (fun x : Real => Real.exp (-u * x))
        (volume.restrict (Set.Ioi 0)) := by
      exact (by fun_prop : Continuous (fun x : Real => Real.exp (-u * x))).aestronglyMeasurable
    exact hexp.mul hkernel.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxNonneg : 0 ≤ x := hx.le
    have hux : 0 ≤ u * x := mul_nonneg hu hxNonneg
    have hexpNonneg : 0 ≤ Real.exp (-u * x) := (Real.exp_pos _).le
    have hexpLe : Real.exp (-u * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hkernelNonneg : 0 ≤ Real.exp (-x + deBruijnPhi x) :=
      (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hexpNonneg hkernelNonneg)]
    exact mul_le_of_le_one_left hkernelNonneg hexpLe

@[simp]
theorem deBruijnAdjointFunction_zero :
    deBruijnAdjointFunction 0 =
      Real.exp (-Real.eulerMascheroniConstant) := by
  unfold deBruijnAdjointFunction
  simpa using integral_deBruijnAdjointKernel

theorem deBruijnAdjointPrimitive_nonneg
    {x : Real} (hx : 0 ≤ x) :
    0 ≤ deBruijnAdjointPrimitive x := by
  unfold deBruijnAdjointPrimitive
  positivity

theorem integrableOn_deBruijnAdjointMoment
    {u : Real} (hu : 0 < u) :
    IntegrableOn (deBruijnAdjointMoment u) (Set.Ioi 0) := by
  let C := Real.exp (-Real.eulerMascheroniConstant)
  let majorant := fun x : Real => C * Real.exp (-u * x)
  have hmajorant : IntegrableOn majorant (Set.Ioi 0) := by
    have hbase := exp_neg_integrableOn_Ioi (0 : Real) hu
    simpa [majorant] using! hbase.const_mul C
  apply hmajorant.mono'
  · have hprimitiveContinuous :
        ContinuousOn deBruijnAdjointPrimitive (Set.Ioi (0 : Real)) := by
      intro x hx
      exact (deBruijnAdjointPrimitive_hasDerivAt hx).continuousAt.continuousWithinAt
    have hprimitiveMeas : AEStronglyMeasurable deBruijnAdjointPrimitive
        (volume.restrict (Set.Ioi 0)) :=
      hprimitiveContinuous.aestronglyMeasurable measurableSet_Ioi
    have hexpMeas : AEStronglyMeasurable (fun x : Real => Real.exp (-u * x))
        (volume.restrict (Set.Ioi 0)) := by
      exact (by fun_prop : Continuous (fun x : Real => Real.exp (-u * x))).aestronglyMeasurable
    have hproduct := hexpMeas.mul hprimitiveMeas
    apply hproduct.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change Real.exp (-u * x) * deBruijnAdjointPrimitive x =
      deBruijnAdjointMoment u x
    unfold deBruijnAdjointMoment deBruijnAdjointPrimitive
    rw [Real.exp_add]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxNonneg : 0 ≤ x := hx.le
    have hprimitiveNonneg := deBruijnAdjointPrimitive_nonneg hxNonneg
    have hprimitiveLe := deBruijnAdjointPrimitive_le_limit hxNonneg
    have hexpNonneg : 0 ≤ Real.exp (-u * x) := (Real.exp_pos _).le
    have heq : deBruijnAdjointMoment u x =
        Real.exp (-u * x) * deBruijnAdjointPrimitive x := by
      unfold deBruijnAdjointMoment deBruijnAdjointPrimitive
      rw [Real.exp_add]
      ring
    rw [heq, Real.norm_of_nonneg (mul_nonneg hexpNonneg hprimitiveNonneg)]
    dsimp [majorant, C]
    nlinarith

theorem deBruijnAdjointFunction_hasDerivAt
    {u : Real} (hu : 0 < u) :
    HasDerivAt deBruijnAdjointFunction
      (-(∫ x in Set.Ioi (0 : Real), deBruijnAdjointMoment (u + 1) x)) u := by
  let F := fun v x : Real =>
    Real.exp (-v * x) * Real.exp (-x + deBruijnPhi x)
  let F' := fun v x : Real =>
    -x * Real.exp (-v * x) * Real.exp (-x + deBruijnPhi x)
  let s := Set.Ioo (u / 2) (3 * u / 2)
  let bound := fun x : Real => deBruijnAdjointMoment (u / 2 + 1) x
  have hF'eq (x : Real) :
      -deBruijnAdjointMoment (u + 1) x = F' u x := by
    have hexp : Real.exp (-(u + 1) * x + deBruijnPhi x) =
        Real.exp (-u * x) * Real.exp (-x + deBruijnPhi x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold F' deBruijnAdjointMoment
    rw [hexp]
    ring
  have hs : s ∈ nhds u := by
    apply Ioo_mem_nhds
    · linarith
    · linarith
  have hFmeas : ∀ᶠ v in nhds u,
      AEStronglyMeasurable (F v) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with v
    have hexp : AEStronglyMeasurable (fun x : Real => Real.exp (-v * x))
        (volume.restrict (Set.Ioi 0)) := by
      exact (by fun_prop : Continuous (fun x : Real => Real.exp (-v * x))).aestronglyMeasurable
    exact hexp.mul integrableOn_deBruijnAdjointKernel.aestronglyMeasurable
  have hFint : Integrable (F u) (volume.restrict (Set.Ioi 0)) := by
    simpa [F] using! integrableOn_deBruijnAdjointFunction_integrand hu.le
  have hboundInt : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have hpos : 0 < u / 2 + 1 := by linarith
    simpa [bound] using! integrableOn_deBruijnAdjointMoment hpos
  have hF'Int : Integrable (F' u) (volume.restrict (Set.Ioi 0)) := by
    have hmoment := integrableOn_deBruijnAdjointMoment (show 0 < u + 1 by linarith)
    apply hmoment.neg.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hF'eq x
  have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      ∀ v ∈ s, ‖F' v x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro v hv
    have hxPos : 0 < x := hx
    have hvLower : u / 2 < v := hv.1
    have hexpLe : Real.exp (-v * x) ≤ Real.exp (-(u / 2) * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hkernelNonneg : 0 ≤ Real.exp (-x + deBruijnPhi x) :=
      (Real.exp_pos _).le
    have hleftNonneg : 0 ≤ x * Real.exp (-v * x) := by positivity
    have hnormEq : ‖F' v x‖ =
        x * Real.exp (-v * x) * Real.exp (-x + deBruijnPhi x) := by
      unfold F'
      have hnonpos :
          -x * Real.exp (-v * x) * Real.exp (-x + deBruijnPhi x) ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hxPos.le)
            (Real.exp_nonneg _)) (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      ring
    have hscaled := mul_le_mul_of_nonneg_left hexpLe hxPos.le
    calc
      ‖F' v x‖ =
          x * Real.exp (-v * x) * Real.exp (-x + deBruijnPhi x) := hnormEq
      _ ≤ x * Real.exp (-(u / 2) * x) *
          Real.exp (-x + deBruijnPhi x) :=
        mul_le_mul_of_nonneg_right hscaled hkernelNonneg
      _ = bound x := by
        unfold bound deBruijnAdjointMoment
        have hexp : Real.exp (-(u / 2 + 1) * x + deBruijnPhi x) =
            Real.exp (-(u / 2) * x) *
              Real.exp (-x + deBruijnPhi x) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
  have hdiff : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      ∀ v ∈ s, HasDerivAt (F · x) (F' v x) v := by
    filter_upwards with x
    intro v _hv
    unfold F F'
    have hinner : HasDerivAt (fun z : Real => -z * x) (-x) v := by
      convert (hasDerivAt_id v).neg.mul_const x using 1 <;> first | rfl | ring
    have hraw := hinner.exp.mul_const (Real.exp (-x + deBruijnPhi x))
    convert hraw using 1 <;> ring
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := F')
    (bound := bound) hs hFmeas hFint hF'Int.aestronglyMeasurable
    hbound hboundInt hdiff
  have hderiv := hresult.2
  have hderiv' : HasDerivAt deBruijnAdjointFunction
      (∫ x in Set.Ioi (0 : Real), F' u x) u := by
    simpa only [deBruijnAdjointFunction, F] using! hderiv
  refine hderiv'.congr_deriv ?_
  rw [← MeasureTheory.integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact (hF'eq x).symm

theorem deBruijnAdjointMoment_eq_exp_mul_primitive
    (u x : Real) :
    deBruijnAdjointMoment u x =
      Real.exp (-u * x) * deBruijnAdjointPrimitive x := by
  unfold deBruijnAdjointMoment deBruijnAdjointPrimitive
  rw [Real.exp_add]
  ring

theorem tendsto_deBruijnAdjointMoment_nhdsGT_zero
    (u : Real) :
    Filter.Tendsto (deBruijnAdjointMoment u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : Real => Real.exp (-u * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hinner : Filter.Tendsto (fun x : Real => -u * x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid : Filter.Tendsto (fun x : Real => x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        (show Filter.Tendsto (fun x : Real => x) (nhds (0 : Real)) (nhds 0)
          from tendsto_id).mono_left inf_le_left
      simpa using (tendsto_const_nhds.mul hid).neg
    simpa using! Real.continuous_exp.continuousAt.tendsto.comp hinner
  have hprod := hexp.mul tendsto_deBruijnAdjointPrimitive_nhdsGT_zero
  have hprod' : Filter.Tendsto
      (fun x : Real => Real.exp (-u * x) * deBruijnAdjointPrimitive x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hprod
  exact Filter.Tendsto.congr' (by
    filter_upwards with x
    exact (deBruijnAdjointMoment_eq_exp_mul_primitive u x).symm) hprod'

theorem tendsto_deBruijnAdjointMoment_atTop
    {u : Real} (hu : 0 < u) :
    Filter.Tendsto (deBruijnAdjointMoment u) atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : Real => Real.exp (-u * x))
      atTop (nhds 0) := by
    have hscale : Filter.Tendsto (fun x : Real => u * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hu).2 tendsto_id
    simpa [Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hprod := hexp.mul tendsto_deBruijnAdjointPrimitive
  have hprod' : Filter.Tendsto
      (fun x : Real => Real.exp (-u * x) * deBruijnAdjointPrimitive x)
      atTop (nhds 0) := by
    simpa using hprod
  exact Filter.Tendsto.congr' (by
    filter_upwards with x
    exact (deBruijnAdjointMoment_eq_exp_mul_primitive u x).symm) hprod'

theorem deBruijnAdjointMoment_continuousWithinAt_zero
    (u : Real) :
    ContinuousWithinAt (deBruijnAdjointMoment u) (Set.Ici 0) 0 := by
  have hright : ContinuousWithinAt (deBruijnAdjointMoment u) (Set.Ioi 0) 0 := by
    unfold ContinuousWithinAt
    simpa [deBruijnAdjointMoment] using
      tendsto_deBruijnAdjointMoment_nhdsGT_zero u
  have hset : Set.Ici (0 : Real) = Set.insert 0 (Set.Ioi 0) := by
    ext x
    change 0 ≤ x ↔ x = 0 ∨ 0 < x
    constructor
    · intro hx
      rcases hx.eq_or_lt with heq | hlt
      · exact Or.inl heq.symm
      · exact Or.inr hlt
    · rintro (rfl | hx)
      · exact le_rfl
      · exact hx.le
  rw [hset]
  exact continuousWithinAt_insert_self.mpr hright

def deBruijnAdjointSpatialDerivative (u x : Real) : Real :=
  Real.exp (-u * x) * Real.exp (-x + deBruijnPhi x) -
    u * deBruijnAdjointMoment u x

theorem deBruijnAdjointMoment_hasDerivAt
    {u x : Real} (hx : 0 < x) :
    HasDerivAt (deBruijnAdjointMoment u)
      (deBruijnAdjointSpatialDerivative u x) x := by
  have hexp : HasDerivAt (fun t : Real => Real.exp (-u * t))
      (-u * Real.exp (-u * x)) x := by
    have hinner : HasDerivAt (fun t : Real => -u * t) (-u) x := by
      convert (hasDerivAt_id x).const_mul (-u) using 1 <;> first | rfl | ring
    convert hinner.exp using 1 <;> ring
  have hprimitive := deBruijnAdjointPrimitive_hasDerivAt hx
  have hraw := hexp.mul hprimitive
  have heq : deBruijnAdjointMoment u =
      fun t : Real => Real.exp (-u * t) * deBruijnAdjointPrimitive t := by
    funext t
    exact deBruijnAdjointMoment_eq_exp_mul_primitive u t
  rw [heq]
  refine hraw.congr_deriv ?_
  unfold deBruijnAdjointSpatialDerivative
  rw [deBruijnAdjointMoment_eq_exp_mul_primitive]
  ring

theorem integrableOn_deBruijnAdjointSpatialDerivative
    {u : Real} (hu : 0 < u) :
    IntegrableOn (deBruijnAdjointSpatialDerivative u) (Set.Ioi 0) := by
  have hfirst := integrableOn_deBruijnAdjointFunction_integrand hu.le
  have hsecond := (integrableOn_deBruijnAdjointMoment hu).const_mul u
  unfold deBruijnAdjointSpatialDerivative
  exact hfirst.sub hsecond

theorem integral_deBruijnAdjointSpatialDerivative
    {u : Real} (hu : 0 < u) :
    (∫ x in Set.Ioi (0 : Real),
        deBruijnAdjointSpatialDerivative u x) = 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (deBruijnAdjointMoment_continuousWithinAt_zero u)
    (fun x hx => deBruijnAdjointMoment_hasDerivAt hx)
    (integrableOn_deBruijnAdjointSpatialDerivative hu)
    (tendsto_deBruijnAdjointMoment_atTop hu)
  simpa [deBruijnAdjointMoment] using h

theorem deBruijnAdjointFunction_eq_mul_moment
    {u : Real} (hu : 0 < u) :
    deBruijnAdjointFunction u =
      u * (∫ x in Set.Ioi (0 : Real), deBruijnAdjointMoment u x) := by
  have hzero := integral_deBruijnAdjointSpatialDerivative hu
  have hfirst := integrableOn_deBruijnAdjointFunction_integrand hu.le
  have hsecond := (integrableOn_deBruijnAdjointMoment hu).const_mul u
  unfold deBruijnAdjointSpatialDerivative at hzero
  rw [MeasureTheory.integral_sub hfirst hsecond,
    MeasureTheory.integral_const_mul] at hzero
  unfold deBruijnAdjointFunction
  linarith

/-- de Bruijn 1950, equation (4.3), on the range needed by Iwaniec. -/
theorem deBruijnAdjoint_equation
    {u : Real} (hu : 1 < u) :
    u * deriv deBruijnAdjointFunction (u - 1) +
      deBruijnAdjointFunction u = 0 := by
  have hderiv := deBruijnAdjointFunction_hasDerivAt (show 0 < u - 1 by linarith)
  have hmoment := deBruijnAdjointFunction_eq_mul_moment (show 0 < u by linarith)
  rw [hderiv.deriv]
  simpa only [sub_add_cancel] using (by linarith :
    u * (-(∫ x in Set.Ioi (0 : Real), deBruijnAdjointMoment u x)) +
      deBruijnAdjointFunction u = 0)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveSeriesRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecGEven_continuousOn_Ici (n : Nat) :
    ContinuousOn (iwaniecGEven n) (Set.Ici (2 : Real)) := by
  let upper : Real := 4 + 2 * n
  let glued := fun s : Real => if s ≤ upper then iwaniecGEven n s else 0
  have hglued : ContinuousOn glued (Set.Ici (2 : Real)) := by
    dsimp [glued]
    apply ContinuousOn.if (p := fun s : Real => s ≤ upper)
    · intro s hs
      have hset : {t : Real | t ≤ upper} = Set.Iic upper := by ext; simp
      have hsFront : s ∈ frontier (Set.Iic upper) := by
        simpa [hset] using hs.2
      have hsEq : s = upper := by
        simpa using frontier_Iic_subset upper hsFront
      subst s
      exact iwaniecGEven_eq_zero_of_boundary n (le_refl upper)
    · apply (iwaniecGEven_GOdd_continuousOn n).1.mono
      intro s hs
      have hset : {t : Real | t ≤ upper} = Set.Iic upper := by ext; simp
      have hsUpper : s ≤ upper := by
        have hclosure := hs.2
        rw [hset, closure_Iic] at hclosure
        exact hclosure
      exact ⟨hs.1, by simpa [upper] using hsUpper⟩
    · exact continuousOn_const
  apply hglued.congr
  intro s hs
  dsimp [glued]
  by_cases hupper : s ≤ upper
  · simp [hupper]
  · rw [if_neg hupper, iwaniecGEven_eq_zero_of_boundary n (le_of_not_ge hupper)]

theorem iwaniecGOdd_continuousOn_Ici (n : Nat) :
    ContinuousOn (iwaniecGOdd n) (Set.Ici (1 : Real)) := by
  let upper : Real := 5 + 2 * n
  let glued := fun s : Real => if s ≤ upper then iwaniecGOdd n s else 0
  have hglued : ContinuousOn glued (Set.Ici (1 : Real)) := by
    dsimp [glued]
    apply ContinuousOn.if (p := fun s : Real => s ≤ upper)
    · intro s hs
      have hset : {t : Real | t ≤ upper} = Set.Iic upper := by ext; simp
      have hsFront : s ∈ frontier (Set.Iic upper) := by
        simpa [hset] using hs.2
      have hsEq : s = upper := by
        simpa using frontier_Iic_subset upper hsFront
      subst s
      exact iwaniecGOdd_eq_zero_of_boundary n (le_refl upper)
    · apply (iwaniecGEven_GOdd_continuousOn n).2.mono
      intro s hs
      have hset : {t : Real | t ≤ upper} = Set.Iic upper := by ext; simp
      have hsUpper : s ≤ upper := by
        have hclosure := hs.2
        rw [hset, closure_Iic] at hclosure
        exact hclosure
      exact ⟨hs.1, by simpa [upper] using hsUpper⟩
    · exact continuousOn_const
  apply hglued.congr
  intro s hs
  dsimp [glued]
  by_cases hupper : s ≤ upper
  · simp [hupper]
  · rw [if_neg hupper, iwaniecGOdd_eq_zero_of_boundary n (le_of_not_ge hupper)]

theorem summable_iwaniecEvenUniformBound :
    Summable (fun n : Nat =>
      iwaniecBaseA * Real.exp (-1) * iwaniecContractionA ^ n) := by
  have hgeom := summable_geometric_of_lt_one
    iwaniecContractionA_nonneg iwaniecContractionA_lt_one
  simpa [mul_assoc] using hgeom.mul_left (iwaniecBaseA * Real.exp (-1))

theorem summable_iwaniecOddUniformBound :
    Summable (fun n : Nat =>
      (Real.exp 1 / 3 * iwaniecBaseA * Real.exp (-1)) *
        iwaniecContractionA ^ n) := by
  have hgeom := summable_geometric_of_lt_one
    iwaniecContractionA_nonneg iwaniecContractionA_lt_one
  exact hgeom.mul_left _

theorem iwaniecGEven_norm_le_uniform
    (n : Nat) {s : Real} (hs : 2 ≤ s) :
    ‖iwaniecGEven n s‖ ≤
      iwaniecBaseA * Real.exp (-1) * iwaniecContractionA ^ n := by
  rw [Real.norm_of_nonneg (iwaniecGEven_nonneg n hs)]
  have hshape := Real.mul_exp_neg_le_exp_neg_one s
  have hbound := iwaniecGEven_geometricBound n hs
  have hscale : 0 ≤ iwaniecBaseA * iwaniecContractionA ^ n :=
    mul_nonneg iwaniecBaseA_nonneg
      (pow_nonneg iwaniecContractionA_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_left hshape hscale
  nlinarith

theorem iwaniecGOdd_norm_le_uniform
    (n : Nat) {s : Real} (hs : 1 ≤ s) :
    ‖iwaniecGOdd n s‖ ≤
      (Real.exp 1 / 3 * iwaniecBaseA * Real.exp (-1)) *
        iwaniecContractionA ^ n := by
  rw [Real.norm_of_nonneg (iwaniecGOdd_nonneg n hs)]
  have hshape := Real.mul_exp_neg_le_exp_neg_one s
  have hbound := iwaniecGOdd_geometricBound n hs
  have hscale : 0 ≤ Real.exp 1 / 3 * iwaniecBaseA *
      iwaniecContractionA ^ n := by
    exact mul_nonneg (mul_nonneg (by positivity) iwaniecBaseA_nonneg)
      (pow_nonneg iwaniecContractionA_nonneg _)
  have hscaled := mul_le_mul_of_nonneg_left hshape hscale
  nlinarith

theorem iwaniecEvenSieveSeries_continuousOn :
    ContinuousOn iwaniecEvenSieveSeries (Set.Ici (2 : Real)) := by
  unfold iwaniecEvenSieveSeries
  apply continuousOn_tsum
  · exact iwaniecGEven_continuousOn_Ici
  · exact summable_iwaniecEvenUniformBound
  · intro n s hs
    exact iwaniecGEven_norm_le_uniform n hs

theorem iwaniecOddSieveSeries_continuousOn :
    ContinuousOn iwaniecOddSieveSeries (Set.Ici (1 : Real)) := by
  unfold iwaniecOddSieveSeries
  apply continuousOn_tsum
  · exact iwaniecGOdd_continuousOn_Ici
  · exact summable_iwaniecOddUniformBound
  · intro n s hs
    exact iwaniecGOdd_norm_le_uniform n hs

theorem tendsto_iwaniecEvenSieveSeries_atTop_zero :
    Tendsto iwaniecEvenSieveSeries atTop (nhds 0) := by
  let C := iwaniecBaseA * (1 - iwaniecContractionA)⁻¹
  have hmajor : Tendsto (fun s : Real => C * (s * Real.exp (-s)))
      atTop (nhds 0) := by
    have hconst : Tendsto (fun _s : Real => C) atTop (nhds C) :=
      tendsto_const_nhds
    simpa [pow_one] using
      hconst.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  apply squeeze_zero' (g := fun s : Real => C * (s * Real.exp (-s)))
  · filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
    exact iwaniecEvenSieveSeries_nonneg hs
  · filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
    have h := iwaniecEvenSieveSeries_le_geometric hs
    convert h using 1 <;> dsimp [C] <;> ring
  · exact hmajor

theorem tendsto_iwaniecOddSieveSeries_atTop_zero :
    Tendsto iwaniecOddSieveSeries atTop (nhds 0) := by
  let C := Real.exp 1 / 3 * iwaniecBaseA *
    (1 - iwaniecContractionA)⁻¹
  have hmajor : Tendsto (fun s : Real => C * (s * Real.exp (-s)))
      atTop (nhds 0) := by
    have hconst : Tendsto (fun _s : Real => C) atTop (nhds C) :=
      tendsto_const_nhds
    simpa [pow_one] using
      hconst.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  apply squeeze_zero' (g := fun s : Real => C * (s * Real.exp (-s)))
  · filter_upwards [eventually_ge_atTop (1 : Real)] with s hs
    exact iwaniecOddSieveSeries_nonneg hs
  · filter_upwards [eventually_ge_atTop (1 : Real)] with s hs
    have h := iwaniecOddSieveSeries_le_geometric hs
    convert h using 1 <;> dsimp [C] <;> ring
  · exact hmajor

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveSeriesDifferential -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecOddSeriesKernel (t : Real) : Real :=
  iwaniecOddSieveSeries (t - 1) / (t - 1)

def iwaniecEvenSeriesKernel (t : Real) : Real :=
  iwaniecEvenSieveSeries (t - 1) / (t - 1)

theorem iwaniecOddSeriesKernel_continuousOn_Ici :
    ContinuousOn iwaniecOddSeriesKernel (Set.Ici (2 : Real)) := by
  have hsub : ContinuousOn (fun t : Real => t - 1) (Set.Ici (2 : Real)) := by
    fun_prop
  have hshift : ContinuousOn (fun t : Real => iwaniecOddSieveSeries (t - 1))
      (Set.Ici (2 : Real)) := by
    apply iwaniecOddSieveSeries_continuousOn.comp hsub
    intro t ht
    have ht' : 2 ≤ t := ht
    change 1 ≤ t - 1
    linarith
  unfold iwaniecOddSeriesKernel
  apply hshift.div hsub
  intro t ht
  have ht' : 2 ≤ t := ht
  change t - 1 ≠ 0
  linarith

theorem iwaniecEvenSeriesKernel_continuousOn_Ici :
    ContinuousOn iwaniecEvenSeriesKernel (Set.Ici (3 : Real)) := by
  have hsub : ContinuousOn (fun t : Real => t - 1) (Set.Ici (3 : Real)) := by
    fun_prop
  have hshift : ContinuousOn (fun t : Real => iwaniecEvenSieveSeries (t - 1))
      (Set.Ici (3 : Real)) := by
    apply iwaniecEvenSieveSeries_continuousOn.comp hsub
    intro t ht
    have ht' : 3 ≤ t := ht
    change 2 ≤ t - 1
    linarith
  unfold iwaniecEvenSeriesKernel
  apply hshift.div hsub
  intro t ht
  have ht' : 3 ≤ t := ht
  change t - 1 ≠ 0
  linarith

theorem iwaniecOddSeriesKernel_nonneg
    {t : Real} (ht : 2 ≤ t) :
    0 ≤ iwaniecOddSeriesKernel t := by
  unfold iwaniecOddSeriesKernel
  exact div_nonneg (iwaniecOddSieveSeries_nonneg (by linarith)) (by linarith)

theorem iwaniecEvenSeriesKernel_nonneg
    {t : Real} (ht : 3 ≤ t) :
    0 ≤ iwaniecEvenSeriesKernel t := by
  unfold iwaniecEvenSeriesKernel
  exact div_nonneg (iwaniecEvenSieveSeries_nonneg (by linarith)) (by linarith)

theorem integrableOn_iwaniecOddSeriesKernel_Ioi
    {s : Real} (hs : 2 ≤ s) :
    IntegrableOn iwaniecOddSeriesKernel (Set.Ioi s) := by
  let P := Real.exp 1 / 3 * iwaniecBaseA *
    (1 - iwaniecContractionA)⁻¹
  let D := P * Real.exp 1
  let majorant := fun t : Real => D * Real.exp (-t)
  have hmajorant : IntegrableOn majorant (Set.Ioi s) := by
    have hbase := exp_neg_integrableOn_Ioi s (show (0 : Real) < 1 by norm_num)
    simpa [majorant] using! hbase.const_mul D
  apply hmajorant.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply iwaniecOddSeriesKernel_continuousOn_Ici.mono
    intro t ht
    exact hs.trans ht.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htS : s < t := ht
    have htTwo : 2 ≤ t := hs.trans htS.le
    have hden : 0 < t - 1 := by linarith
    have hseries := iwaniecOddSieveSeries_le_geometric (by linarith : 1 ≤ t - 1)
    have hPNonneg : 0 ≤ P := by
      dsimp [P]
      have hinv : 0 ≤ (1 - iwaniecContractionA)⁻¹ := by
        exact inv_nonneg.mpr (sub_nonneg.mpr iwaniecContractionA_lt_one.le)
      exact mul_nonneg (mul_nonneg (by positivity) iwaniecBaseA_nonneg) hinv
    have hkernelNonneg := iwaniecOddSeriesKernel_nonneg htTwo
    rw [Real.norm_of_nonneg hkernelNonneg]
    apply (div_le_iff₀ hden).2
    dsimp [majorant, D, P]
    have hexp : Real.exp (-(t - 1)) = Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    rw [hexp] at hseries
    nlinarith

theorem integrableOn_iwaniecEvenSeriesKernel_Ioi
    {s : Real} (hs : 3 ≤ s) :
    IntegrableOn iwaniecEvenSeriesKernel (Set.Ioi s) := by
  let P := iwaniecBaseA * (1 - iwaniecContractionA)⁻¹
  let D := P * Real.exp 1
  let majorant := fun t : Real => D * Real.exp (-t)
  have hmajorant : IntegrableOn majorant (Set.Ioi s) := by
    have hbase := exp_neg_integrableOn_Ioi s (show (0 : Real) < 1 by norm_num)
    simpa [majorant] using! hbase.const_mul D
  apply hmajorant.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply iwaniecEvenSeriesKernel_continuousOn_Ici.mono
    intro t ht
    exact hs.trans ht.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htS : s < t := ht
    have htThree : 3 ≤ t := hs.trans htS.le
    have hden : 0 < t - 1 := by linarith
    have hseries := iwaniecEvenSieveSeries_le_geometric (by linarith : 2 ≤ t - 1)
    have hPNonneg : 0 ≤ P := by
      dsimp [P]
      have hinv : 0 ≤ (1 - iwaniecContractionA)⁻¹ := by
        exact inv_nonneg.mpr (sub_nonneg.mpr iwaniecContractionA_lt_one.le)
      exact mul_nonneg iwaniecBaseA_nonneg hinv
    have hkernelNonneg := iwaniecEvenSeriesKernel_nonneg htThree
    rw [Real.norm_of_nonneg hkernelNonneg]
    apply (div_le_iff₀ hden).2
    dsimp [majorant, D, P]
    have hexp : Real.exp (-(t - 1)) = Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    rw [hexp] at hseries
    nlinarith

/-- A reusable FTC lemma for an improper tail with a locally continuous,
integrable kernel. -/
theorem hasDerivAt_integral_Ioi_of_integrableOn_of_continuousOn
    {kernel : Real → Real} {lower s : Real} (hls : lower < s)
    (hint : IntegrableOn kernel (Set.Ioi lower))
    (hcont : ContinuousOn kernel (Set.Ioi lower)) :
    HasDerivAt (fun a : Real => ∫ x in Set.Ioi a, kernel x) (-kernel s) s := by
  have hinterval : IntervalIntegrable kernel volume lower s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hls.le]
    exact hint.mono_set Set.Ioc_subset_Ioi_self
  have hcontAt : ContinuousAt kernel s :=
    isOpen_Ioi.continuousOn_iff.mp hcont hls
  have hmeas : StronglyMeasurableAtFilter kernel (nhds s) :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioi s hls
  have hprimitive := intervalIntegral.integral_hasDerivAt_right
    hinterval hmeas hcontAt
  let tailModel := fun a : Real =>
    (∫ x in Set.Ioi lower, kernel x) - ∫ x in lower..a, kernel x
  have hlocal : HasDerivAt tailModel (-kernel s) s := by
    dsimp [tailModel]
    convert (hasDerivAt_const s (∫ x in Set.Ioi lower, kernel x)).sub hprimitive using 1 <;>
      ring
  have heq : (fun a : Real => ∫ x in Set.Ioi a, kernel x) =ᶠ[nhds s] tailModel := by
    filter_upwards [Ioi_mem_nhds hls] with a ha
    have hinta : IntegrableOn kernel (Set.Ioi a) :=
      hint.mono_set (Set.Ioi_subset_Ioi ha.le)
    have hadd := integral_interval_add_Ioi hint hinta
    dsimp [tailModel]
    linarith
  exact hlocal.congr_of_eventuallyEq heq

theorem iwaniecOddSeriesTail_hasDerivAt
    {s : Real} (hs : 2 < s) :
    HasDerivAt (fun a : Real => ∫ t in Set.Ioi a, iwaniecOddSeriesKernel t)
      (-iwaniecOddSeriesKernel s) s := by
  let lower := (s + 2) / 2
  have hlower : 2 ≤ lower := by dsimp [lower]; linarith
  have hls : lower < s := by dsimp [lower]; linarith
  exact hasDerivAt_integral_Ioi_of_integrableOn_of_continuousOn hls
    (integrableOn_iwaniecOddSeriesKernel_Ioi hlower)
    (iwaniecOddSeriesKernel_continuousOn_Ici.mono (by
      intro t ht
      exact hlower.trans ht.le))

theorem iwaniecEvenSeriesTail_hasDerivAt
    {s : Real} (hs : 3 < s) :
    HasDerivAt (fun a : Real => ∫ t in Set.Ioi a, iwaniecEvenSeriesKernel t)
      (-iwaniecEvenSeriesKernel s) s := by
  let lower := (s + 3) / 2
  have hlower : 3 ≤ lower := by dsimp [lower]; linarith
  have hls : lower < s := by dsimp [lower]; linarith
  exact hasDerivAt_integral_Ioi_of_integrableOn_of_continuousOn hls
    (integrableOn_iwaniecEvenSeriesKernel_Ioi hlower)
    (iwaniecEvenSeriesKernel_continuousOn_Ici.mono (by
      intro t ht
      exact hlower.trans ht.le))

theorem iwaniecOddSieveSeries_hasDerivAt
    {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecOddSieveSeries (-iwaniecEvenSeriesKernel s) s := by
  have htail := iwaniecEvenSeriesTail_hasDerivAt hs
  have heq : iwaniecOddSieveSeries =ᶠ[nhds s]
      (fun a : Real => ∫ t in Set.Ioi a, iwaniecEvenSeriesKernel t) := by
    filter_upwards [Ioi_mem_nhds hs] with a ha
    exact iwaniecOddSieveSeries_eq_integral_Ioi ha.le
  exact htail.congr_of_eventuallyEq heq

theorem iwaniecGTwo_hasDerivAt_of_two_lt_of_lt_four
    {s : Real} (hlower : 2 < s) (hupper : s < 4) :
    HasDerivAt iwaniecGTwo (1 - 3 / (s - 1)) s := by
  let formula := fun x : Real => 3 * Real.log (3 / (x - 1)) + x - 4
  have hden : s - 1 ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : Real => x - 1) 1 s :=
    (hasDerivAt_id s).sub_const 1
  have hinner : HasDerivAt (fun x : Real => 3 / (x - 1))
      (-3 / (s - 1) ^ 2) s := by
    convert (hasDerivAt_const s (3 : Real)).div hsub hden using 1 <;>
      field_simp <;> ring
  have hinnerNe : (3 : Real) / (s - 1) ≠ 0 :=
    div_ne_zero (by norm_num) hden
  have hraw := ((hinner.log hinnerNe).const_mul 3).add
      (hasDerivAt_id s) |>.sub_const 4
  have hformula : HasDerivAt formula (1 - 3 / (s - 1)) s := by
    dsimp [formula]
    convert hraw using 1 <;> try rfl
    field_simp [hden]
    ring
  have heq : iwaniecGTwo =ᶠ[nhds s] formula := by
    filter_upwards [Ioo_mem_nhds hlower hupper] with x hx
    exact iwaniecGTwo_eq hx.1.le hx.2.le
  exact hformula.congr_of_eventuallyEq heq

theorem iwaniecGTwo_hasDerivAt_of_four_lt
    {s : Real} (hs : 4 < s) :
    HasDerivAt iwaniecGTwo 0 s := by
  have hzero := hasDerivAt_const s (0 : Real)
  have heq : iwaniecGTwo =ᶠ[nhds s] (fun _x : Real => 0) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact iwaniecGTwo_eq_zero_of_four_le hx.le
  exact hzero.congr_of_eventuallyEq heq

theorem iwaniecGTwo_hasDerivAt_four :
    HasDerivAt iwaniecGTwo 0 4 := by
  let formula := fun x : Real => 3 * Real.log (3 / (x - 1)) + x - 4
  have hden : (4 : Real) - 1 ≠ 0 := by norm_num
  have hsub : HasDerivAt (fun x : Real => x - 1) 1 4 :=
    (hasDerivAt_id 4).sub_const 1
  have hinner : HasDerivAt (fun x : Real => 3 / (x - 1))
      (-3 / ((4 : Real) - 1) ^ 2) 4 := by
    convert (hasDerivAt_const 4 (3 : Real)).div hsub hden using 1 <;>
      field_simp <;> ring
  have hinnerNe : (3 : Real) / ((4 : Real) - 1) ≠ 0 :=
    div_ne_zero (by norm_num) hden
  have hraw := ((hinner.log hinnerNe).const_mul 3).add
      (hasDerivAt_id 4) |>.sub_const 4
  have hformula : HasDerivAt formula 0 4 := by
    dsimp [formula]
    convert hraw using 1 <;> norm_num
  have hleft : HasDerivWithinAt iwaniecGTwo 0 (Set.Iic (4 : Real)) 4 := by
    have heq : iwaniecGTwo =ᶠ[nhdsWithin (4 : Real) (Set.Iic 4)] formula := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (Ioi_mem_nhds (show (2 : Real) < 4 by norm_num)),
        self_mem_nhdsWithin] with x hxLower hxUpper
      exact iwaniecGTwo_eq hxLower.le hxUpper
    apply hformula.hasDerivWithinAt.congr_of_eventuallyEq heq
    norm_num [formula, iwaniecGTwo]
  have hright : HasDerivWithinAt iwaniecGTwo 0 (Set.Ici (4 : Real)) 4 := by
    have hzero : HasDerivWithinAt (fun _x : Real => (0 : Real)) 0
        (Set.Ici (4 : Real)) 4 :=
      (hasDerivAt_const (4 : Real) (0 : Real)).hasDerivWithinAt
    apply hzero.congr_of_mem
    · intro x hx
      exact iwaniecGTwo_eq_zero_of_four_le hx
    · simp
  simpa using hleft.union hright

theorem iwaniecEvenSieveSeries_hasDerivAt_of_lt_four
    {s : Real} (hlower : 2 < s) (hupper : s < 4) :
    HasDerivAt iwaniecEvenSieveSeries
      (-iwaniecOddSeriesKernel s + (1 - 3 / (s - 1))) s := by
  have htail := iwaniecOddSeriesTail_hasDerivAt hlower
  have hg := iwaniecGTwo_hasDerivAt_of_two_lt_of_lt_four hlower hupper
  have hsum := htail.add hg
  have heq : iwaniecEvenSieveSeries =ᶠ[nhds s]
      (fun a : Real =>
        (∫ t in Set.Ioi a, iwaniecOddSeriesKernel t) + iwaniecGTwo a) := by
    filter_upwards [Ioi_mem_nhds hlower] with a ha
    simpa [iwaniecOddSeriesKernel] using
      iwaniecEvenSieveSeries_eq_integral_Ioi_add_gTwo ha.le
  exact hsum.congr_of_eventuallyEq heq

theorem iwaniecEvenSieveSeries_hasDerivAt_of_four_lt
    {s : Real} (hs : 4 < s) :
    HasDerivAt iwaniecEvenSieveSeries (-iwaniecOddSeriesKernel s) s := by
  have htail := iwaniecOddSeriesTail_hasDerivAt (by linarith : 2 < s)
  have hg := iwaniecGTwo_hasDerivAt_of_four_lt hs
  have hsum := htail.add hg
  have heq : iwaniecEvenSieveSeries =ᶠ[nhds s]
      (fun a : Real =>
        (∫ t in Set.Ioi a, iwaniecOddSeriesKernel t) + iwaniecGTwo a) := by
    filter_upwards [Ioi_mem_nhds (by linarith : 2 < s)] with a ha
    simpa [iwaniecOddSeriesKernel] using
      iwaniecEvenSieveSeries_eq_integral_Ioi_add_gTwo ha.le
  have hraw : HasDerivAt
      (fun a : Real =>
        (∫ t in Set.Ioi a, iwaniecOddSeriesKernel t) + iwaniecGTwo a)
      (-iwaniecOddSeriesKernel s) s := by
    convert hsum using 1 <;> ring
  exact hraw.congr_of_eventuallyEq heq

theorem iwaniecEvenSieveSeries_hasDerivAt_four :
    HasDerivAt iwaniecEvenSieveSeries (-iwaniecOddSeriesKernel 4) 4 := by
  have htail := iwaniecOddSeriesTail_hasDerivAt (by norm_num : (2 : Real) < 4)
  have hg := iwaniecGTwo_hasDerivAt_four
  have hsum := htail.add hg
  have heq : iwaniecEvenSieveSeries =ᶠ[nhds (4 : Real)]
      (fun a : Real =>
        (∫ t in Set.Ioi a, iwaniecOddSeriesKernel t) + iwaniecGTwo a) := by
    filter_upwards [Ioi_mem_nhds (show (2 : Real) < 4 by norm_num)] with a ha
    simpa [iwaniecOddSeriesKernel] using
      iwaniecEvenSieveSeries_eq_integral_Ioi_add_gTwo ha.le
  have hraw : HasDerivAt
      (fun a : Real =>
        (∫ t in Set.Ioi a, iwaniecOddSeriesKernel t) + iwaniecGTwo a)
      (-iwaniecOddSeriesKernel 4) 4 := by
    convert hsum using 1 <;> ring
  exact hraw.congr_of_eventuallyEq heq

theorem iwaniecOddSieveSeries_deriv_eq
    {s : Real} (hs : 3 < s) :
    deriv iwaniecOddSieveSeries s =
      -iwaniecEvenSieveSeries (s - 1) / (s - 1) := by
  rw [(iwaniecOddSieveSeries_hasDerivAt hs).deriv]
  unfold iwaniecEvenSeriesKernel
  ring

theorem iwaniecEvenSieveSeries_deriv_eq_of_lt_four
    {s : Real} (hlower : 2 < s) (hupper : s < 4) :
    deriv iwaniecEvenSieveSeries s =
      -iwaniecOddSieveSeries (s - 1) / (s - 1) +
        1 - 3 / (s - 1) := by
  rw [(iwaniecEvenSieveSeries_hasDerivAt_of_lt_four hlower hupper).deriv]
  unfold iwaniecOddSeriesKernel
  ring

theorem iwaniecEvenSieveSeries_deriv_eq_of_four_lt
    {s : Real} (hs : 4 < s) :
    deriv iwaniecEvenSieveSeries s =
      -iwaniecOddSieveSeries (s - 1) / (s - 1) := by
  rw [(iwaniecEvenSieveSeries_hasDerivAt_of_four_lt hs).deriv]
  unfold iwaniecOddSeriesKernel
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveMExtension -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


def iwaniecSieveNormalizationC : Real :=
  iwaniecOddSieveSeries 3 + 3

/-- Iwaniec's continuation of `M=f+F` from page 9 back to `[2,3]`. -/
def iwaniecMExtended (s : Real) : Real :=
  if s ≤ 3 then
    iwaniecSieveNormalizationC - s + iwaniecEvenSieveSeries s
  else
    iwaniecEvenSieveSeries s + iwaniecOddSieveSeries s

theorem iwaniecSieveNormalizationC_pos :
    0 < iwaniecSieveNormalizationC := by
  unfold iwaniecSieveNormalizationC
  have hnonneg := iwaniecOddSieveSeries_nonneg (by norm_num : (1 : Real) ≤ 3)
  linarith

theorem iwaniecMExtended_of_le_three
    {s : Real} (hs : s ≤ 3) :
    iwaniecMExtended s =
      iwaniecSieveNormalizationC - s + iwaniecEvenSieveSeries s := by
  simp [iwaniecMExtended, hs]

theorem iwaniecMExtended_of_three_lt
    {s : Real} (hs : 3 < s) :
    iwaniecMExtended s =
      iwaniecEvenSieveSeries s + iwaniecOddSieveSeries s := by
  simp [iwaniecMExtended, not_le.mpr hs]

theorem iwaniecMExtended_of_three_le
    {s : Real} (hs : 3 ≤ s) :
    iwaniecMExtended s =
      iwaniecEvenSieveSeries s + iwaniecOddSieveSeries s := by
  rcases hs.eq_or_lt with heq | hlt
  · subst s
    rw [iwaniecMExtended_of_le_three (le_refl (3 : Real))]
    unfold iwaniecSieveNormalizationC
    ring
  · exact iwaniecMExtended_of_three_lt hlt

theorem iwaniecMExtended_continuousOn :
    ContinuousOn iwaniecMExtended (Set.Ici (2 : Real)) := by
  let left := fun s : Real =>
    iwaniecSieveNormalizationC - s + iwaniecEvenSieveSeries s
  let right := fun s : Real =>
    iwaniecEvenSieveSeries s + iwaniecOddSieveSeries s
  have hpiece : ContinuousOn (fun s : Real => if s ≤ 3 then left s else right s)
      (Set.Ici (2 : Real)) := by
    apply ContinuousOn.if (p := fun s : Real => s ≤ 3)
    · intro s hs
      have hset : {t : Real | t ≤ 3} = Set.Iic 3 := by ext; simp
      have hsFront : s ∈ frontier (Set.Iic (3 : Real)) := by
        simpa [hset] using hs.2
      have hsEq : s = 3 := by simpa using frontier_Iic_subset (3 : Real) hsFront
      subst s
      dsimp [left, right, iwaniecSieveNormalizationC]
      ring
    · have hleft : ContinuousOn left (Set.Ici (2 : Real)) := by
        dsimp [left]
        exact (continuousOn_const.sub continuousOn_id).add
          iwaniecEvenSieveSeries_continuousOn
      exact hleft.mono Set.inter_subset_left
    · have hright : ContinuousOn right (Set.Ici (3 : Real)) := by
        dsimp [right]
        exact (iwaniecEvenSieveSeries_continuousOn.mono
          (Set.Ici_subset_Ici.mpr (by norm_num))).add
          (iwaniecOddSieveSeries_continuousOn.mono
            (Set.Ici_subset_Ici.mpr (by norm_num)))
      apply hright.mono
      intro s hs
      have hsClosure := hs.2
      have hset : {t : Real | ¬t ≤ 3} = Set.Ioi 3 := by ext; simp
      rw [hset, closure_Ioi] at hsClosure
      exact hsClosure
  apply hpiece.congr
  intro s hs
  by_cases hthree : s ≤ 3
  · simp [iwaniecMExtended, hthree, left]
  · simp [iwaniecMExtended, hthree, right]

theorem iwaniecMExtended_hasDerivAt_of_three_lt_of_lt_four
    {s : Real} (hlower : 3 < s) (hupper : s < 4) :
    HasDerivAt iwaniecMExtended
      (-iwaniecMExtended (s - 1) / (s - 1)) s := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_of_lt_four
    (by linarith : 2 < s) hupper
  have hF := iwaniecOddSieveSeries_hasDerivAt hlower
  have hsum := hf.add hF
  have heq : iwaniecMExtended =ᶠ[nhds s]
      (fun x : Real => iwaniecEvenSieveSeries x + iwaniecOddSieveSeries x) := by
    filter_upwards [Ioi_mem_nhds hlower] with x hx
    exact iwaniecMExtended_of_three_lt hx
  have hraw := hsum.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  rw [iwaniecMExtended_of_le_three (by linarith : s - 1 ≤ 3)]
  unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
  rw [iwaniecOddSieveSeries_eq_three (by linarith : 1 ≤ s - 1)
      (by linarith : s - 1 ≤ 3)]
  unfold iwaniecSieveNormalizationC
  field_simp [show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecMExtended_hasDerivAt_of_four_lt
    {s : Real} (hs : 4 < s) :
    HasDerivAt iwaniecMExtended
      (-iwaniecMExtended (s - 1) / (s - 1)) s := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_of_four_lt hs
  have hF := iwaniecOddSieveSeries_hasDerivAt (by linarith : 3 < s)
  have hsum := hf.add hF
  have heq : iwaniecMExtended =ᶠ[nhds s]
      (fun x : Real => iwaniecEvenSieveSeries x + iwaniecOddSieveSeries x) := by
    filter_upwards [Ioi_mem_nhds (by linarith : 3 < s)] with x hx
    exact iwaniecMExtended_of_three_lt hx
  have hraw := hsum.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  rw [iwaniecMExtended_of_three_lt (by linarith : 3 < s - 1)]
  unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
  field_simp [show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecMExtended_hasDerivAt_four :
    HasDerivAt iwaniecMExtended
      (-iwaniecMExtended (4 - 1) / (4 - 1)) 4 := by
  have hf := iwaniecEvenSieveSeries_hasDerivAt_four
  have hF := iwaniecOddSieveSeries_hasDerivAt (by norm_num : (3 : Real) < 4)
  have hsum := hf.add hF
  have heq : iwaniecMExtended =ᶠ[nhds (4 : Real)]
      (fun x : Real => iwaniecEvenSieveSeries x + iwaniecOddSieveSeries x) := by
    filter_upwards [Ioi_mem_nhds (show (3 : Real) < 4 by norm_num)] with x hx
    exact iwaniecMExtended_of_three_lt hx
  have hraw := hsum.congr_of_eventuallyEq heq
  refine hraw.congr_deriv ?_
  rw [iwaniecMExtended_of_le_three (by norm_num : (4 : Real) - 1 ≤ 3)]
  unfold iwaniecOddSeriesKernel iwaniecEvenSeriesKernel
  unfold iwaniecSieveNormalizationC
  norm_num
  ring

theorem iwaniecMExtended_hasDerivAt
    {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecMExtended
      (-iwaniecMExtended (s - 1) / (s - 1)) s := by
  rcases lt_trichotomy s 4 with hlt | heq | hgt
  · exact iwaniecMExtended_hasDerivAt_of_three_lt_of_lt_four hs hlt
  · subst s
    exact iwaniecMExtended_hasDerivAt_four
  · exact iwaniecMExtended_hasDerivAt_of_four_lt hgt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecSieveMConservation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecMPrimitive (s : Real) : Real :=
  ∫ x in (2 : Real)..s, iwaniecMExtended x

def iwaniecMConservation (s : Real) : Real :=
  (s - 1) * iwaniecMExtended s -
    (iwaniecMPrimitive s - iwaniecMPrimitive (s - 1))

theorem iwaniecMExtended_intervalIntegrable
    {a b : Real} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable iwaniecMExtended volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply iwaniecMExtended_continuousOn.mono
  intro x hx
  have hmin : 2 ≤ min a b := le_min ha hb
  exact hmin.trans hx.1

theorem iwaniecMExtended_continuousAt
    {s : Real} (hs : 2 < s) :
    ContinuousAt iwaniecMExtended s :=
  iwaniecMExtended_continuousOn.continuousAt (Ici_mem_nhds hs)

theorem iwaniecMPrimitive_hasDerivAt
    {s : Real} (hs : 2 < s) :
    HasDerivAt iwaniecMPrimitive (iwaniecMExtended s) s := by
  have hcontIoi : ContinuousOn iwaniecMExtended (Set.Ioi (2 : Real)) :=
    iwaniecMExtended_continuousOn.mono Set.Ioi_subset_Ici_self
  unfold iwaniecMPrimitive
  exact intervalIntegral.integral_hasDerivAt_right
    (iwaniecMExtended_intervalIntegrable (le_refl 2) hs.le)
    (hcontIoi.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (iwaniecMExtended_continuousAt hs)

theorem iwaniecMPrimitive_sub_shift_eq_window
    {s : Real} (hs : 3 ≤ s) :
    iwaniecMPrimitive s - iwaniecMPrimitive (s - 1) =
      ∫ x in (s - 1)..s, iwaniecMExtended x := by
  unfold iwaniecMPrimitive
  exact intervalIntegral.integral_interval_sub_left
    (iwaniecMExtended_intervalIntegrable (le_refl 2) (by linarith))
    (iwaniecMExtended_intervalIntegrable (le_refl 2) (by linarith))

theorem iwaniecMConservation_hasDerivAt
    {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecMConservation 0 s := by
  have hM := iwaniecMExtended_hasDerivAt hs
  have hfactor : HasDerivAt (fun x : Real => x - 1) 1 s :=
    (hasDerivAt_id s).sub_const 1
  have hproduct := hfactor.mul hM
  have hprimRight := iwaniecMPrimitive_hasDerivAt (by linarith : 2 < s)
  have hprimLeft := (iwaniecMPrimitive_hasDerivAt
      (by linarith : 2 < s - 1)).comp s hfactor
  have hwindow := hprimRight.sub hprimLeft
  have hraw := hproduct.sub hwindow
  unfold iwaniecMConservation
  convert hraw using 1 <;> try rfl
  field_simp [show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecMConservation_eq_of_three_lt
    {s t : Real} (hs : 3 < s) (ht : 3 < t) :
    iwaniecMConservation s = iwaniecMConservation t := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
  · intro x hx
    exact (iwaniecMConservation_hasDerivAt hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (iwaniecMConservation_hasDerivAt hx).deriv
  · exact hs
  · exact ht

theorem tendsto_iwaniecMExtended_atTop_zero :
    Tendsto iwaniecMExtended atTop (nhds 0) := by
  have hsum := tendsto_iwaniecEvenSieveSeries_atTop_zero.add
    tendsto_iwaniecOddSieveSeries_atTop_zero
  have heq : (fun s : Real =>
      iwaniecEvenSieveSeries s + iwaniecOddSieveSeries s) =ᶠ[atTop]
      iwaniecMExtended := by
    filter_upwards [eventually_ge_atTop (3 : Real)] with s hs
    exact (iwaniecMExtended_of_three_le hs).symm
  simpa only [zero_add] using hsum.congr' heq

def iwaniecMGeometricConstant : Real :=
  (iwaniecBaseA + Real.exp 1 / 3 * iwaniecBaseA) *
    (1 - iwaniecContractionA)⁻¹

theorem iwaniecMGeometricConstant_nonneg :
    0 ≤ iwaniecMGeometricConstant := by
  unfold iwaniecMGeometricConstant
  apply mul_nonneg
  · exact add_nonneg iwaniecBaseA_nonneg
      (mul_nonneg (by positivity) iwaniecBaseA_nonneg)
  · exact inv_nonneg.mpr (sub_nonneg.mpr iwaniecContractionA_lt_one.le)

theorem iwaniecMExtended_le_geometric
    {s : Real} (hs : 3 ≤ s) :
    iwaniecMExtended s ≤
      iwaniecMGeometricConstant * (s * Real.exp (-s)) := by
  have heven := iwaniecEvenSieveSeries_le_geometric (by linarith : 2 ≤ s)
  have hodd := iwaniecOddSieveSeries_le_geometric (by linarith : 1 ≤ s)
  rw [iwaniecMExtended_of_three_le hs]
  calc
    iwaniecEvenSieveSeries s + iwaniecOddSieveSeries s ≤
        ((iwaniecBaseA * s * Real.exp (-s)) *
          (1 - iwaniecContractionA)⁻¹) +
        ((Real.exp 1 / 3 * iwaniecBaseA * s * Real.exp (-s)) *
          (1 - iwaniecContractionA)⁻¹) := add_le_add heven hodd
    _ = iwaniecMGeometricConstant * (s * Real.exp (-s)) := by
      unfold iwaniecMGeometricConstant
      ring

theorem tendsto_sub_one_mul_iwaniecMExtended_atTop_zero :
    Tendsto (fun s : Real => (s - 1) * iwaniecMExtended s)
      atTop (nhds 0) := by
  let majorant := fun s : Real =>
    iwaniecMGeometricConstant * (s ^ 2 * Real.exp (-s))
  have hmajor : Tendsto majorant atTop (nhds 0) := by
    have hconst : Tendsto (fun _s : Real => iwaniecMGeometricConstant)
        atTop (nhds iwaniecMGeometricConstant) := tendsto_const_nhds
    simpa [majorant] using
      hconst.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  apply squeeze_zero' (g := majorant)
  · filter_upwards [eventually_ge_atTop (3 : Real)] with s hs
    exact mul_nonneg (by linarith)
      (by
        rw [iwaniecMExtended_of_three_le hs]
        exact add_nonneg (iwaniecEvenSieveSeries_nonneg (by linarith))
          (iwaniecOddSieveSeries_nonneg (by linarith)))
  · filter_upwards [eventually_ge_atTop (3 : Real)] with s hs
    have hM := iwaniecMExtended_le_geometric hs
    calc
      (s - 1) * iwaniecMExtended s ≤
          (s - 1) * (iwaniecMGeometricConstant *
            (s * Real.exp (-s))) :=
        mul_le_mul_of_nonneg_left hM (by linarith)
      _ ≤ s * (iwaniecMGeometricConstant *
            (s * Real.exp (-s))) := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact mul_nonneg iwaniecMGeometricConstant_nonneg
          (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = majorant s := by dsimp [majorant]; ring
  · exact hmajor

theorem tendsto_iwaniecMWindowIntegral_atTop_zero :
    Tendsto (fun s : Real => ∫ x in (s - 1)..s, iwaniecMExtended x)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp tendsto_iwaniecMExtended_atTop_zero
      (ε / 2) (half_pos hε) with ⟨A, hA⟩
  refine ⟨max (A + 1) 4, ?_⟩
  intro s hs
  have hsA : A + 1 ≤ s := (le_max_left _ _).trans hs
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s - 1) (b := s) (C := ε / 2) (f := iwaniecMExtended) (by
      intro x hx
      have hle : s - 1 ≤ x := by
        rw [Set.uIoc_of_le (by linarith : s - 1 ≤ s)] at hx
        exact hx.1.le
      have hdist := hA x (by linarith : A ≤ x)
      simpa [dist_eq_norm] using hdist.le)
  calc
    dist (∫ x in (s - 1)..s, iwaniecMExtended x) 0 =
        ‖∫ x in (s - 1)..s, iwaniecMExtended x‖ := by
      simpa using (dist_zero_right (∫ x in (s - 1)..s, iwaniecMExtended x))
    _ ≤ (ε / 2) * |s - (s - 1)| := hbound
    _ = ε / 2 := by rw [show s - (s - 1) = 1 by ring]; simp
    _ < ε := half_lt_self hε

theorem tendsto_iwaniecMConservation_atTop_zero :
    Tendsto iwaniecMConservation atTop (nhds 0) := by
  have hraw := tendsto_sub_one_mul_iwaniecMExtended_atTop_zero.sub
    tendsto_iwaniecMWindowIntegral_atTop_zero
  have heq : (fun s : Real =>
      (s - 1) * iwaniecMExtended s -
        ∫ x in (s - 1)..s, iwaniecMExtended x) =ᶠ[atTop]
      iwaniecMConservation := by
    filter_upwards [eventually_ge_atTop (3 : Real)] with s hs
    unfold iwaniecMConservation
    rw [iwaniecMPrimitive_sub_shift_eq_window hs]
  simpa only [sub_self] using hraw.congr' heq

theorem iwaniecMConservation_eq_zero_of_three_lt
    {s : Real} (hs : 3 < s) :
    iwaniecMConservation s = 0 := by
  have heq : (fun _t : Real => iwaniecMConservation s) =ᶠ[atTop]
      iwaniecMConservation := by
    filter_upwards [eventually_gt_atTop (3 : Real)] with t ht
    exact iwaniecMConservation_eq_of_three_lt hs ht
  have hsame : Tendsto iwaniecMConservation atTop
      (nhds (iwaniecMConservation s)) :=
    (tendsto_const_nhds : Tendsto (fun _t : Real => iwaniecMConservation s)
      atTop (nhds (iwaniecMConservation s))).congr' heq
  exact tendsto_nhds_unique hsame tendsto_iwaniecMConservation_atTop_zero

theorem iwaniecMPrimitive_continuousWithinAt_two :
    ContinuousWithinAt iwaniecMPrimitive (Set.Ici (2 : Real)) 2 := by
  have hlocal : ContinuousOn iwaniecMPrimitive (Set.Icc (2 : Real) 4) := by
    simpa [iwaniecMPrimitive, Set.uIcc_of_le (by norm_num : (2 : Real) ≤ 4)] using!
      intervalIntegral.continuousOn_primitive_interval'
        (iwaniecMExtended_intervalIntegrable (le_refl 2) (by norm_num : (2 : Real) ≤ 4))
        (show (2 : Real) ∈ Set.uIcc 2 4 by simp)
  have hsets : Set.Icc (2 : Real) 4 =ᶠ[nhds (2 : Real)] Set.Ici 2 := by
    filter_upwards [Iic_mem_nhds (show (2 : Real) < 4 by norm_num)] with x hx
    apply propext
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, hx⟩
  exact (hlocal 2 (show (2 : Real) ∈ Set.Icc 2 4 by constructor <;> norm_num)).congr_set hsets

theorem iwaniecMConservation_continuousWithinAt_three :
    ContinuousWithinAt iwaniecMConservation (Set.Ioi (3 : Real)) 3 := by
  have hM : ContinuousAt iwaniecMExtended 3 :=
    iwaniecMExtended_continuousAt (by norm_num)
  have hfactor : ContinuousAt (fun s : Real => s - 1) 3 := by fun_prop
  have hproduct : ContinuousAt
      (fun s : Real => (s - 1) * iwaniecMExtended s) 3 := hfactor.mul hM
  have hprimRight : ContinuousAt iwaniecMPrimitive 3 :=
    (iwaniecMPrimitive_hasDerivAt (by norm_num)).continuousAt
  have hshift : ContinuousWithinAt (fun s : Real => s - 1)
      (Set.Ioi (3 : Real)) 3 := hfactor.continuousWithinAt
  have hmaps : Set.MapsTo (fun s : Real => s - 1)
      (Set.Ioi (3 : Real)) (Set.Ici (2 : Real)) := by
    intro s hs
    change 3 < s at hs
    exact (by linarith : 2 ≤ s - 1)
  have hprimLeft : ContinuousWithinAt
      (fun s : Real => iwaniecMPrimitive (s - 1)) (Set.Ioi (3 : Real)) 3 :=
    by
      simpa [Function.comp_def] using
        ContinuousWithinAt.comp_of_eq
          (f := fun s : Real => s - 1) (g := iwaniecMPrimitive)
          iwaniecMPrimitive_continuousWithinAt_two hshift hmaps (by norm_num)
  unfold iwaniecMConservation
  exact hproduct.continuousWithinAt.sub
    (hprimRight.continuousWithinAt.sub hprimLeft)

theorem iwaniecMConservation_three_eq_zero :
    iwaniecMConservation 3 = 0 := by
  have heq : iwaniecMConservation =ᶠ[nhdsWithin (3 : Real) (Set.Ioi 3)]
      (fun _s : Real => (0 : Real)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact iwaniecMConservation_eq_zero_of_three_lt hs
  have hzero : Tendsto iwaniecMConservation
      (nhdsWithin (3 : Real) (Set.Ioi 3)) (nhds 0) :=
    (tendsto_const_nhds : Tendsto (fun _s : Real => (0 : Real))
      (nhdsWithin (3 : Real) (Set.Ioi 3)) (nhds 0)).congr' heq.symm
  exact tendsto_nhds_unique iwaniecMConservation_continuousWithinAt_three.tendsto hzero

theorem integral_log_three_div_sub_one_two_three :
    (∫ x in (2 : Real)..3, Real.log (3 / (x - 1))) =
      1 + Real.log 3 - 2 * Real.log 2 := by
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun u : Real => Real.log (3 / u)) 1]
  norm_num
  have hpoint :
      (∫ u in (1 : Real)..2, Real.log (3 / u)) =
        ∫ u in (1 : Real)..2, (Real.log 3 - Real.log u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    change Real.log (3 / u) = Real.log 3 - Real.log u
    have huIcc : u ∈ Set.Icc (1 : Real) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : Real) ≤ 2)] using hu
    rw [Real.log_div (by norm_num : (3 : Real) ≠ 0)
      (ne_of_gt ((by norm_num : (0 : Real) < 1).trans_le huIcc.1))]
  rw [hpoint]
  rw [intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable 1 2) intervalIntegrable_log']
  simp [integral_log]
  ring

theorem integral_iwaniecMExtended_two_three :
    (∫ x in (2 : Real)..3, iwaniecMExtended x) =
      (iwaniecEvenSieveSeries 4 + iwaniecSieveNormalizationC - 4) +
        iwaniecSieveNormalizationC *
          (1 + Real.log 3 - 2 * Real.log 2) := by
  let base := iwaniecEvenSieveSeries 4 + iwaniecSieveNormalizationC - 4
  let logTerm := fun x : Real => Real.log (3 / (x - 1))
  have hpoint :
      (∫ x in (2 : Real)..3, iwaniecMExtended x) =
        ∫ x in (2 : Real)..3,
          (base + iwaniecSieveNormalizationC * logTerm x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxIcc : x ∈ Set.Icc (2 : Real) 3 := by
      simpa [Set.uIcc_of_le (by norm_num : (2 : Real) ≤ 3)] using hx
    rw [iwaniecMExtended_of_le_three hxIcc.2]
    rw [iwaniecEvenSieveSeries_local_formula hxIcc.1
      (hxIcc.2.trans (by norm_num : (3 : Real) ≤ 4))]
    dsimp [base, logTerm]
    unfold iwaniecSieveNormalizationC
    ring
  rw [hpoint]
  have hlogCont : ContinuousOn logTerm (Set.Icc (2 : Real) 3) := by
    intro x hx
    dsimp [logTerm]
    have hden : x - 1 ≠ 0 := by linarith [hx.1]
    have hsub : ContinuousAt (fun y : Real => y - 1) x := by fun_prop
    have hdiv : ContinuousAt (fun y : Real => 3 / (y - 1)) x :=
      continuousAt_const.div hsub hden
    exact (hdiv.log (div_ne_zero (by norm_num) hden)).continuousWithinAt
  have hlogInt : IntervalIntegrable logTerm volume (2 : Real) 3 :=
    by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le (by norm_num : (2 : Real) ≤ 3)] using hlogCont
  rw [intervalIntegral.integral_add
    (continuous_const.intervalIntegrable 2 3)
    (hlogInt.const_mul iwaniecSieveNormalizationC)]
  simp only [intervalIntegral.integral_const, sub_self, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [integral_log_three_div_sub_one_two_three]
  dsimp [base, logTerm]
  ring

theorem iwaniecMConservation_three_eq_evenSeries_two_sub_two :
    iwaniecMConservation 3 = iwaniecEvenSieveSeries 2 - 2 := by
  have hfThree := iwaniecEvenSieveSeries_local_formula
    (by norm_num : (2 : Real) ≤ 3) (by norm_num : (3 : Real) ≤ 4)
  have hfTwo := iwaniecEvenSieveSeries_local_formula
    (le_refl (2 : Real)) (by norm_num : (2 : Real) ≤ 4)
  unfold iwaniecMConservation
  rw [iwaniecMPrimitive_sub_shift_eq_window (le_refl (3 : Real))]
  norm_num
  rw [iwaniecMExtended_of_three_le (le_refl (3 : Real))]
  rw [integral_iwaniecMExtended_two_three]
  rw [hfThree, hfTwo]
  unfold iwaniecSieveNormalizationC
  norm_num
  rw [Real.log_div (by norm_num : (3 : Real) ≠ 0)
    (by norm_num : (2 : Real) ≠ 0)]
  ring

theorem iwaniecEvenSieveSeries_two :
    iwaniecEvenSieveSeries 2 = 2 := by
  linarith [iwaniecMConservation_three_eq_zero,
    iwaniecMConservation_three_eq_evenSeries_two_sub_two]

end

end Erdos1212Kernel
end
