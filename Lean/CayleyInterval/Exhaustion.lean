import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Comparison through towers of finite double covers and two successive limits in (5).
Vertices over one level are enumerated by the old vertices times Bool. Only the
fibre inequality is needed, with no regularity or transitivity of these finite graphs.
-/

namespace CayleyInterval.Cover
open Filter Topology
noncomputable section

/-- A finite tower with the correlation vector at each level, remembering the
composite projection. Each step takes the two-lift comparison as input. -/
inductive DoubleTower {α : Type} [Fintype α] (base : α → ℝ) :
    (β : Type) → [Fintype β] → (β → α) → (β → ℝ) → Prop where
  | bottom : DoubleTower base α id base
  | step {β : Type} [Fintype β] {π : β → α} {f : β → ℝ}
      (previous : DoubleTower base β π f)
      (u : β × Bool → ℝ) (compare : ∀ x, f x ≤ u (x, true) + u (x, false)) :
      DoubleTower base (β × Bool) (fun y => π y.1) u

variable {α β : Type} [Fintype α] [Fintype β] {base : α → ℝ} {up : β → ℝ} {π : β → α}

/-- Propagate every nonnegative weight on the bottom vertices. The choice
vanishing at the root leaves the full top root fibre free for the path gain. -/
theorem DoubleTower.weighted (tower : DoubleTower base β π up)
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, w x * base x ≤ ∑ y, w (π y) * up y := by
  induction tower with
  | bottom => exact le_rfl
  | @step γ _ p f previous u compare ih =>
    refine ih.trans ?_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro x _
    rw [Fintype.sum_bool, ← mul_add]
    exact mul_le_mul_of_nonneg_left (compare x) (hw _)

/-- Recover the comparison on any individual fibre of the composite. -/
theorem DoubleTower.fibre [DecidableEq α] (tower : DoubleTower base β π up) (o : α) :
    base o ≤ ∑ y, if π y = o then up y else 0 := by
  have h := tower.weighted (fun x => if x = o then 1 else 0)
    (by intro x; by_cases h : x = o <;> simp [h])
  simpa [ite_mul] using h

/-- The path ending in a second lift of the root can be in the final cover.
There is no need to identify the first level at which it fails to close. -/
theorem DoubleTower.gain (tower : DoubleTower base β π up)
    {o : α} {x y : β} {δ : ℝ} (px : π x = o) (py : π y = o) (dist : x ≠ y)
    (diag : base o = up x) (witness : δ ≤ up y) (hu : ∀ i, 0 ≤ up i) :
    (∑ i, base i) + δ ≤ ∑ j, up j := by
  classical
  let w : α → ℝ := fun i => if i = o then 0 else 1
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w; split <;> norm_num
  have dec : (∑ i, base i) = (∑ i, w i * base i) + base o := by
    calc
      _ = ∑ i, (w i * base i + if i = o then base o else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = o <;> simp [w, h]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [dec, diag]
  calc
    _ ≤ (∑ j, w (π j) * up j) + up x + up y :=
      add_le_add (add_le_add (tower.weighted w hw) le_rfl) witness
    _ = ∑ j, (w (π j) * up j + (if j = x then up x else 0) +
              (if j = y then up y else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases ix : i = x
      · subst i
        simp [w, px, dist]
      by_cases iy : i = y
      · subst i
        simp [w, py, dist.symm]
      by_cases po : π i = o <;> simp [w, ix, iy, po, hu i]

/-- At each fixed radius n+1 the common ball supplies a single lower bound,
with both tails at most A times r^n, for all sufficiently late approximants.
The starting index may depend on the radius. -/
def BallApprox (A r : ℝ) (v : ℕ → ℝ) (V : ℝ) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in atTop, ∃ b : ℝ,
    b ≤ v i ∧ v i ≤ b + A * r ^ n ∧ b ≤ V ∧ V ≤ b + A * r ^ n

theorem BallApprox.converges {A r V : ℝ} {v : ℕ → ℝ}
    (h : BallApprox A r v V) (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto v atTop (𝓝 V) := by
  have lim : Tendsto (fun n : ℕ => A * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul A
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
  change A * r ^ n < ε at hn
  filter_upwards [h n] with i hi
  obtain ⟨b, hv1, hv2, hV1, hV2⟩ := hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A finite certificate can use a different number of sheets and different
finite vertex types at every approximation. The simple path extracted from
the witness walk has length k, which can be strictly less than L. -/
inductive FiniteWitness (t : ℝ) (L : ℕ) : ℝ → ℝ → Prop where
  | make {U V : Type} [Fintype U] [Fintype V] {f : U → ℝ} {g : V → ℝ} {p : V → U}
      (tower : DoubleTower f V p g) {o : U} {x y : V} {k : ℕ}
      (px : p x = o) (py : p y = o) (ne : x ≠ y)
      (diag : f o = g x) (len : k ≤ L) (path : t ^ k ≤ g y)
      (pos : ∀ i, 0 ≤ g i) :
      FiniteWitness t L (∑ i, f i) (∑ j, g j)

theorem FiniteWitness.gain {t Y X : ℝ} {L : ℕ}
    (h : FiniteWitness t L Y X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Y + t ^ L ≤ X := by
  cases h with
  | make tower px py ne diag len path pos =>
    exact tower.gain px py ne diag ((pow_le_pow_of_le_one ht ht' len).trans path) pos

/-- Two-stage passage to the limit. First keep the finite base W_n fixed and
use successive finite covers i to approximate its rooted covering component.
Then let n grow in both graphs. All three ball errors decay geometrically.
No uniform rate in n is required for agreement of the finite covers. -/
theorem exhaust_gain {t X Y A r : ℝ} {L : ℕ}
    {baseSum component : ℕ → ℝ} {finiteSum : ℕ → ℕ → ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r < 1)
    (baseBalls : BallApprox A r baseSum Y)
    (coverBalls : BallApprox A r component X)
    (models : ∀ᶠ n in atTop, BallApprox A r (finiteSum n) (component n) ∧
      ∀ᶠ i in atTop, FiniteWitness t L (baseSum n) (finiteSum n i)) :
    t ^ L ≤ X - Y := by
  have persistent : ∀ᶠ n in atTop, baseSum n + t ^ L ≤ component n := by
    filter_upwards [models] with n hn
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hn.1.converges hr hr') ?_
    filter_upwards [hn.2] with i hi
    exact hi.gain ht ht'
  have gap := le_of_tendsto_of_tendsto
    ((baseBalls.converges hr hr').add_const (t ^ L)) (coverBalls.converges hr hr') persistent
  linarith

/-- A ball profile stores the free susceptibility at radii 1, 2, ...
A is the constant in (3) and r is (b-1)t. -/
def BallTail (A r V : ℝ) (balls : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, balls n ≤ V ∧ V ≤ balls n + A * r ^ n

/-- Subgraph exhaustion uses only monotonicity and eventual containment of
each fixed ball, with no error estimates for the exhausting subgraphs. -/
theorem BallTail.exhaust {A r V : ℝ} {balls v : ℕ → ℝ}
    (tail : BallTail A r V balls) (sub : ∀ i, v i ≤ V)
    (contains : ∀ n, ∀ᶠ i in atTop, balls n ≤ v i) :
    BallApprox A r v V := by
  intro n
  filter_upwards [contains n] with i hi
  exact ⟨balls n, hi, (sub i).trans (tail n).2, tail n⟩

/-- Finite covers need not be subgraphs of the graph they approximate.
Instead use (3) on both sides and equality of balls when the loop test
has reached twice the radius plus one. -/
theorem BallTail.lifts {A r V : ℝ} {balls v : ℕ → ℝ} {small : ℕ → ℕ → ℝ}
    (tail : BallTail A r V balls) (finite : ∀ i, BallTail A r (v i) (small i))
    (same : ∀ n i, 2 * (n + 1) + 1 ≤ i → small i n = balls n) :
    BallApprox A r v V := by
  intro n
  filter_upwards [eventually_ge_atTop (2 * (n + 1) + 1)] with i hi
  have h := finite i n
  rw [same n i hi] at h
  exact ⟨balls n, h.1, h.2, tail n⟩

/-- The gap in (5) with the two different approximation mechanisms explicit.
The same numerical constants work for every finite cover and component. -/
theorem exhaust_gain_of_balls {t X Y A r : ℝ} {L : ℕ}
    {baseSum component baseBall coverBall : ℕ → ℝ}
    {finiteSum componentBall : ℕ → ℕ → ℝ} {finiteBall : ℕ → ℕ → ℕ → ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r < 1)
    (baseTail : BallTail A r Y baseBall) (coverTail : BallTail A r X coverBall)
    (subBase : ∀ n, baseSum n ≤ Y) (subCover : ∀ n, component n ≤ X)
    (containsBase : ∀ k, ∀ᶠ n in atTop, baseBall k ≤ baseSum n)
    (containsCover : ∀ k, ∀ᶠ n in atTop, coverBall k ≤ component n)
    (componentTail : ∀ n, BallTail A r (component n) (componentBall n))
    (finiteTail : ∀ n i, BallTail A r (finiteSum n i) (finiteBall n i))
    (same : ∀ n k i, 2 * (k + 1) + 1 ≤ i → finiteBall n i k = componentBall n k)
    (path : ∀ᶠ n in atTop, ∀ i, L ≤ i → FiniteWitness t L (baseSum n) (finiteSum n i)) :
    t ^ L ≤ X - Y := by
  refine exhaust_gain (finiteSum := finiteSum) ht ht' hr hr'
    (baseTail.exhaust subBase containsBase) (coverTail.exhaust subCover containsCover) ?_
  filter_upwards [path] with n hn
  refine ⟨(componentTail n).lifts (finiteTail n) (same n), ?_⟩
  filter_upwards [eventually_ge_atTop L] with i hi
  exact hn i hi

end
end CayleyInterval.Cover
