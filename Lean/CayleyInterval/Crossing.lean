import CayleyInterval.Selection
import CayleyInterval.Estimates

/-! A single-temperature version of the argument. Given the signed variation
bounds and the empty relation value, we construct a solution of (4). All
assumptions on the physical susceptibility are displayed in LampData. -/
namespace CayleyInterval
open Set
noncomputable section

structure LampData (N : ℕ) (t : ℝ) (χ : Set ℕ → ℝ) where
  level : ℕ → ℕ
  first : level 0 = N
  start : ∀ i, N ≤ level i
  later : ∀ i, ∃ T : Finset ℕ,
    2 * 3 ^ level i ≤ T.card ∧ ∀ j ∈ T, i < j ∧ level j = level i + 1
  tree : χ ∅ = (1 + t) / (1 - 4 * t)
  dec : Antitone χ
  localχ : Local (fun S => -χ S)
  change : ∀ i S, i ∉ S →
    t ^ (4 * level i + 4) ≤ χ S - χ (insert i S) ∧
    χ S - χ (insert i S) ≤ 10 ^ 11 * t ^ (4 * level i + 3) * (32 / 25) ^ (4 * level i)

theorem lamp_overlap {N : ℕ} {t D : ℝ} {χ : Set ℕ → ℝ} (h : LampData N t χ)
    (hD : 0 < D) (ht : 1 / D ≤ t)
    (hN : 10 ^ 11 * D ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ N) :
    Overlap (fun S => -χ S) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  apply overlap_of_batch (fun _ _ hab => neg_le_neg (h.dec hab))
  intro i
  obtain ⟨T,card,later⟩ := h.later i
  refine ⟨T,t^(4*h.level i + 8),10^11*t^(4*h.level i+3)*(32/25)^(4*h.level i),
    fun j hj => (later j hj).1,?_,?_,?_⟩
  · intro j hj S hs
    have low := (h.change j S hs).1
    rw [(later j hj).2, show 4 * (h.level i + 1) + 4 = 4 * h.level i + 8 by omega] at low
    linarith
  · intro S hs
    linarith [(h.change i S hs).2]
  · have card' : 2 * (3:ℝ) ^ h.level i ≤ T.card := by exact_mod_cast card
    exact (overlap_bound (h.start i) hD ht hN).trans_le
      (mul_le_mul_of_nonneg_right card' (by positivity))

/-- Y is the unique required susceptibility of the five-generator factor.
C is its susceptibility on the tree. -/
theorem target_gap {t d a : ℝ} {L : ℕ} (hd : 6 ≤ d) (ha : a = 1/(d-1))
    (hl : a ≤ t) (hu : t ≤ a + a^L / (72*d)) :
    let C := (1+t)/(1-4*t)
    let Y := (1+t)/((d-5)*t)
    Y ≤ C ∧ C - Y < t^L := by
  have hd1 : 0 < d - 1 := by linarith
  have hd5 : 0 < d - 5 := by linarith
  have hd0 : 0 < d := by linarith
  have ha0 : 0 < a := ha.symm ▸ (by positivity : 0 < 1 / (d-1))
  have ht : 0 < t := ha0.trans_le hl
  have hav : a ≤ 1/5 := by rw [ha,div_le_div_iff₀ hd1 (by norm_num : (0:ℝ)<5)]; linarith
  have hw : a^L / (72*d) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_one₀ ha0.le (show a ≤ 1 by linarith) (n:=L)]
  have ht' : t ≤ 21 / 100 := by linarith
  have hden : 0 < 1-4*t := by linarith
  have he : (d-1)*a=1 := by rw [ha]; field_simp
  have hb : 0 ≤ (d-1)*t-1 := by nlinarith
  have hw' : 72*d*(t-a) ≤ a^L := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (by linarith)
  have he' : (d-1)*t-1 ≤ t^L/72 := by
    have hdif : 72*((d-1)*t-1) ≤ a^L := by nlinarith
    linarith [pow_le_pow_left₀ ha0.le hl L]
  let C := (1+t)/(1-4*t)
  let Y := (1+t)/((d-5)*t)
  have hc : C ≤ 8 := (div_le_iff₀ hden).mpr (by linarith)
  have hC0 : 0 < C := by unfold C; positivity
  have hY0 : 0 < Y := by unfold Y; positivity
  have hle : Y ≤ C := by
    unfold Y C
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + t) hb]
  have hcy : C*Y ≤ 64 := by nlinarith [mul_le_mul_of_nonneg_left hle hC0.le]
  have ident : (C-Y)*(1+t)=C*Y*((d-1)*t-1) := by
    have ec : C * (1-4*t) = 1+t := div_mul_cancel₀ _ hden.ne'
    have ey : Y * ((d-5)*t) = 1+t := div_mul_cancel₀ _ (by positivity)
    rw [show (d-1)*t-1 = (d-5)*t-(1-4*t) by ring]
    rw [mul_sub, mul_assoc C Y, mul_comm C Y, mul_assoc Y C, ec,ey,sub_mul]
  have hlt : C * Y * ((d-1)*t-1) ≤ 64*(t^L/72) :=
    mul_le_mul hcy he' hb (by norm_num)
  exact ⟨hle, by nlinarith [pow_pos ht L]⟩

theorem crossing {t d a : ℝ} {N : ℕ} {χ : Set ℕ → ℝ} (hd : 6 ≤ d)
    (hN : 10 ^ 11 * (d-1) ^ 5 < 2 * (3 / (32 / 25 : ℝ) ^ 4) ^ N)
    (ha : a = 1/(d-1)) (hl : a ≤ t) (hu : t ≤ a + a^(4*N+4) / (72*d))
    (h : LampData N t χ) :
    ∃ S, 1 - 1 / χ S + (d - 5) * t / (1 + t) = 1 := by
  let Y := (1+t)/((d-5)*t)
  have hd1 : 0 < d - 1 := by linarith
  have hd5 : 0 < d - 5 := by linarith
  have ht : 1/(d-1) ≤ t := ha ▸ hl
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hov := lamp_overlap h hd1 ht hN
  obtain ⟨hlow, hgap⟩ := target_gap hd ha hl hu
  have hstart := (h.change 0 ∅ (by simp)).1
  rw [h.first, h.tree] at hstart
  have he : -χ ∅ ≤ -Y := by rw [h.tree]; exact neg_le_neg hlow
  have hu' : -Y ≤ -χ univ := by
    apply neg_le_neg
    refine le_trans (h.dec (subset_univ (insert (0:ℕ) ∅))) ?_
    unfold Y
    linarith
  obtain ⟨S,hS⟩ := attain h.localχ hov he hu'
  refine ⟨S, ?_⟩
  have eq : χ S = Y := neg_injective hS
  rw [eq]
  unfold Y
  rw [one_div, inv_div, sub_add_cancel]

end
end CayleyInterval
