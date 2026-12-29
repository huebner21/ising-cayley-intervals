import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A rational number strictly inside the degree-six interval

The endpoint is expressed in logarithms, and its hyperbolic tangent is verified.
All tail estimates hold at symbolic cutoffs. The specialization to equation (2)
requires no evaluation of the 604-term rational sum.
-/

namespace CayleyInterval

/-- The derivative of tanh is between zero and one. The mean value theorem
transfers both bounds to the change in t over any coupling interval. -/
theorem tanh_interval {x y : ℝ} (h : x ≤ y) :
    Real.tanh x ≤ Real.tanh y ∧ Real.tanh y ≤ Real.tanh x + (y - x) := by
  rcases h.eq_or_lt with rfl | hxy
  · simp
  have hd (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
    have hu := (Real.hasDerivAt_sinh u).fun_div (Real.hasDerivAt_cosh u)
      (Real.cosh_pos u).ne'
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at hu
    rw [show Real.tanh = fun z => Real.sinh z / Real.cosh z from
      funext Real.tanh_eq_sinh_div_cosh]
    exact hu
  have hc : Continuous Real.tanh := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨c, _, hs⟩ := exists_hasDerivAt_eq_slope Real.tanh
    (fun u => 1 / Real.cosh u ^ 2) hxy hc.continuousOn (fun u _ => hd u)
  have hpos := sub_pos.mpr hxy
  have hdiff := (div_eq_iff hpos.ne').mp hs.symm
  have hmax : 1 / Real.cosh c ^ 2 ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (Real.one_le_cosh c))
  constructor
  · apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg (by positivity) hpos.le
  · rw [add_comm (Real.tanh x), ← sub_le_iff_le_add, hdiff]
    exact mul_le_of_le_one_left hpos.le hmax

/-- The lower endpoint of (1) at degree six. -/
noncomputable def sixTree : ℝ := Real.log (3 / 2) / 2

theorem tanh_sixTree : Real.tanh sixTree = 1 / 5 := by
  have h : sixTree + sixTree = Real.log (3 / 2) := by unfold sixTree; ring
  rw [Real.tanh_eq, ← mul_div_mul_right _ _ (Real.exp_pos sixTree).ne',
      sub_mul, add_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      h, Real.exp_log (by norm_num)]
  norm_num

/-- The logarithmic expansion with odd exponents, starting at exponent one. -/
theorem sixTree_series :
    HasSum (fun j : ℕ => (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) sixTree := by
  have h := Real.hasSum_log_one_add_inv (by norm_num : (0 : ℝ) < 2)
  rw [show 1 + (2 : ℝ)⁻¹ = 3 / 2 by norm_num, show (2 : ℝ) * 2 + 1 = 5 by norm_num] at h
  convert h.mul_left (1 / 2) using 1
  · funext j
    ring
  · unfold sixTree
    ring

/-- The first n terms as an exact rational sum. -/
def sixPartial (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, 1 / ((2 * (j : ℚ) + 1) * 5 ^ (2 * j + 1))

theorem sixPartial_cast (n : ℕ) :
    (sixPartial n : ℝ) =
      ∑ j ∈ Finset.range n, (1 / 5 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  unfold sixPartial
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, one_pow, div_div, mul_comm (2 * (j : ℝ) + 1)]

/-- At every cutoff the tail is positive and bounded by a geometric series. -/
theorem sixTree_tail (n : ℕ) :
    0 < sixTree - (sixPartial n : ℝ) ∧
    sixTree - (sixPartial n : ℝ) ≤ (1 / 5 : ℝ) ^ (2 * n + 1) / (1 - 1 / 25) := by
  rw [sixPartial_cast]
  have htail := (hasSum_nat_add_iff' n).mpr sixTree_series
  constructor
  · exact lt_of_lt_of_le (by positivity) (le_hasSum htail 0 (by intros; positivity))
  · have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 25)
        (by norm_num)).mul_left ((1 / 5 : ℝ) ^ (2 * n + 1))
    rw [div_eq_mul_inv _ (1 - 1 / 25)]
    refine hasSum_le (fun i => ?_) htail hg
    dsimp only
    refine le_trans (div_le_self (by positivity) (by simp; positivity)) ?_
    rw [show 2 * (i + n) + 1 = (2 * n + 1) + 2 * i by ring, pow_add, pow_mul,
        show (1 / 5 : ℝ) ^ 2 = 1 / 25 by norm_num]

/-- The first n odd terms plus the correction 5^(−2n). -/
def sixTarget (n : ℕ) : ℚ := 1 / 5 ^ (2 * n) + sixPartial n

theorem sixTarget_bounds (n : ℕ) :
    19 / 24 * (1 / 5 : ℝ) ^ (2 * n) ≤ (sixTarget n : ℝ) - sixTree ∧
    (sixTarget n : ℝ) - sixTree < (1 / 5 : ℝ) ^ (2 * n) := by
  obtain ⟨hl, hu⟩ := sixTree_tail n
  have hcast : (sixTarget n : ℝ) = (1 / 5 : ℝ) ^ (2 * n) + (sixPartial n : ℝ) := by
    unfold sixTarget
    push_cast
    rw [div_pow, one_pow]
  rw [hcast]
  have hscale (x : ℝ) : x * (1 / 5) / (1 - 1 / 25) = 5 / 24 * x := by ring
  rw [pow_succ, hscale] at hu
  constructor
  · linarith only [hu]
  · linarith only [hl]

/-- The same correction works at every cutoff at least two. -/
theorem sixTarget_interval (m : ℕ) :
    sixTree < (sixTarget (m + 2) : ℝ) ∧
    (sixTarget (m + 2) : ℝ) < sixTree + (1 / 5 : ℝ) ^ (2 * m) / 432 := by
  obtain ⟨hl, hu⟩ := sixTarget_bounds (m + 2)
  constructor
  · exact sub_pos.mp (lt_of_lt_of_le (by positivity) hl)
  · rw [add_comm sixTree, ← sub_lt_iff_lt_add]
    refine hu.trans ?_
    rw [show 2 * (m + 2) = 2 * m + 4 by ring, pow_add, div_eq_mul_inv _ 432]
    exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

/-- Equation (2), a rational with final odd exponent 1207. -/
def q : ℚ := 1 / 5 ^ 1208 + ∑ j ∈ Finset.range 604,
  1 / ((2 * (j : ℚ) + 1) * 5 ^ (2 * j + 1))

/-- Explicit margins from bounding the omitted powers starting at 1209. -/
theorem q_bounds :
    19 / 24 * (1 / 5 : ℝ) ^ 1208 ≤ (q : ℝ) - sixTree ∧
    (q : ℝ) - sixTree < (1 / 5 : ℝ) ^ 1208 :=
  sixTarget_bounds 604

/-- The rational in (2) lies strictly inside (1) for d = 6 and N = 300. -/
theorem q_in_degree_six_interval :
    sixTree < (q : ℝ) ∧ (q : ℝ) < sixTree + (1 / 5 : ℝ) ^ 1204 / 432 :=
  sixTarget_interval 602

end CayleyInterval
