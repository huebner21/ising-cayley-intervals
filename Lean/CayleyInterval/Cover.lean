import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The two FKG steps of the double cover comparison. The cut-down law is
expressed by conditioning the larger edge configuration on absent extra
edges. The balance event and that conditioning are decreasing. The second
application is on agreement sets, with the balance probability as a tilt.
The finite spin expansions identifying these functions are mathematical
inputs. The lattice inequality itself is proved by Mathlib.
-/

noncomputable section
namespace CayleyInterval.Cover

variable {α : Type*} [DistribLattice α] [Fintype α]

def mass (μ f : α → ℝ) := ∑ x, μ x * f x

def LatticeCondition (μ : α → ℝ) :=
  ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)

theorem cut_down {μ ok closed : α → ℝ} (p : 0 ≤ μ) (a : LatticeCondition μ)
    (q : 0 ≤ ok) (r : 0 ≤ closed) (c : Antitone ok) (e : Antitone closed)
    (hp : 0 < ∑ x, μ x) (he : 0 < mass μ closed) :
    mass μ ok / (∑ x, μ x) ≤ mass μ (fun x => ok x * closed x) / mass μ closed := by
  rw [div_le_div_iff₀ hp he, mul_comm _ (∑ x, μ x)]
  let u : OrderDual α → ℝ := μ
  have ad : ∀ x y : OrderDual α, u x * u y ≤ u (x ⊓ y) * u (x ⊔ y) := by
    intro x y
    rw [mul_comm (u (x ⊓ y))]
    exact a x y
  exact fkg (α := OrderDual α) ok closed u p q r (fun _ _ h => c h) (fun _ _ h => e h) ad

omit [Fintype α] in
theorem product_lattice {u v : α → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (au : LatticeCondition u) (av : LatticeCondition v) :
    LatticeCondition (fun x => u x * v x) := by
  intro x y
  rw [mul_mul_mul_comm, mul_mul_mul_comm (u (x ⊓ y))]
  exact mul_le_mul (au x y) (av x y) (mul_nonneg (hv x) (hv y))
    (mul_nonneg (hu _) (hu _))

theorem fibre_sum {μ f r : α → ℝ} {base lift₁ lift₂ : ℝ} (p : 0 ≤ μ)
    (a : LatticeCondition μ) (q : 0 ≤ f) (s : 0 ≤ r)
    (m : Monotone f) (n : Monotone r)
    (hp : 0 < ∑ x, μ x) (hr : 0 < mass μ r)
    (copies : base = 2 * (mass μ f / (∑ x, μ x)))
    (twisted : lift₁ + lift₂ = 2 * (mass μ (fun x => f x * r x) / mass μ r)) :
    base ≤ lift₁ + lift₂ := by
  rw [copies, twisted]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_div_iff₀ hp hr, mul_comm _ (∑ x, μ x)]
  exact fkg f r μ p q s m n a

omit [DistribLattice α] in
theorem path_gain [DecidableEq α] (base up down : α → ℝ) (o : α)
    (t : ℝ) (k : ℕ) (h : ∀ x, base x ≤ up x + down x)
    (diag : base o = up o) (other : t ^ k ≤ down o) :
    (∑ x, base x) + t ^ k ≤ ∑ x, (up x + down x) := by
  let z (x : α) := if x = o then t ^ k else 0
  have hz : (∑ x, z x) = t ^ k := by simp [z]
  rw [← hz, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x = o
  · subst x
    simpa [z, diag] using other
  · simpa [z, hx] using h x

end CayleyInterval.Cover

