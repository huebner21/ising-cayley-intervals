import CayleyInterval.Crossing
import CayleyInterval.Rational
import Mathlib.Algebra.Order.Floor.Ring

/-! Composition in the physical temperature variable. The input is a family
satisfying LampData at a single temperature. The result is the susceptibility
equation. Its interpretation as the magnetic critical point is in the paper. -/
namespace CayleyInterval
open Real

theorem crossing_at_K {K K₀ d : ℝ} {N : ℕ} {χ : Set ℕ → ℝ} (hd : 6 ≤ d)
    (hN : 10 ^ 11 * (d-1) ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ N)
    (tree : tanh K₀ = 1/(d-1)) (lo : K₀ ≤ K)
    (hi : K ≤ K₀ + (1/(d-1))^(4*N+4) / (72*d))
    (h : LampData N (tanh K) χ) :
    ∃ S, 1 - 1 / χ S + (d - 5) * tanh K / (1 + tanh K) = 1 := by
  obtain ⟨hl,hu⟩ := tanh_interval lo
  apply crossing hd hN tree hl _ h
  rw [tree] at hu ⊢
  linarith

theorem rational_crossing {χ : Set ℕ → ℝ} (h : LampData 300 (tanh q) χ) :
    ∃ S, 1 - 1 / χ S + tanh q / (1 + tanh q) = 1 := by
  have hn : 10 ^ 11 * ((6:ℝ)-1) ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ 300 := by
    rw [show (6:ℝ)-1=5 by norm_num]
    exact start_six
  have htree : tanh sixTree = 1/((6:ℝ)-1) := by rw [tanh_sixTree]; norm_num
  have hu : (q:ℝ) ≤ sixTree + (1/((6:ℝ)-1))^(4*300+4) / (72*6) := by
    rw [show (6:ℝ)-1=5 by norm_num, show (72:ℝ)*6=432 by norm_num]
    exact q_in_degree_six_interval.2.le
  obtain ⟨S,hs⟩ := crossing_at_K (by norm_num) hn htree q_in_degree_six_interval.1.le hu h
  rw [show (6:ℝ)-5=1 by norm_num] at hs
  exact ⟨S,by simpa using hs⟩

/-- At small K, set y = coth K. The lower degree obstruction and the
realization strip of Theorem 1(3) meet at the least possible integer. -/
theorem least_degree {y : ℝ} (hy : 0 ≤ y) {P : ℕ → Prop}
    (path : ∀ d, P d → y ≤ (d:ℝ) - 1)
    (strip : ∀ d : ℕ, (d:ℝ) - 3 ≤ y → y ≤ (d:ℝ) - 1 → P d) :
    P (⌈y⌉₊+1) ∧ ∀ d, P d → ⌈y⌉₊ + 1 ≤ d := by
  constructor
  · apply strip
    · push_cast
      linarith [Nat.ceil_lt_add_one hy]
    · push_cast
      linarith [Nat.le_ceil y]
  · intro d hp
    have hh := path d hp
    have hd : 1 ≤ d := by
      exact_mod_cast (show (1:ℝ) ≤ (d:ℝ) by linarith)
    have hceil : ⌈y⌉₊ ≤ d - 1 := Nat.ceil_le.mpr (by rw [Nat.cast_sub hd,Nat.cast_one];exact hh)
    omega

end CayleyInterval
