import Target95
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original LYM denominators, and the integer objective for arbitrary graphs. -/

namespace RankThree95
open Finset
variable {n : ℕ} {R : Finset (Fin n)} {E : Family n}

/-- A single uniform rank contributes its cardinality divided by the original binomial. -/
theorem weight_uniform {F : Family n} {k : ℕ} (h : ∀ X ∈ F, X.card = k) :
    weight F = (F.card : ℚ) / n.choose k := by
  unfold weight
  calc
    _ = ∑ _X ∈ F, (n.choose k : ℚ)⁻¹ := sum_congr rfl fun X hx ↦ by rw [h X hx]
    _ = _ := by rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Equation (1), without any assumption on the number of remaining vertices. -/
theorem weight_fromGraph (hE : E ⊆ R.powersetCard 2) :
    weight (fromGraph R E) =
      ((n : ℚ) - R.card) / n + ((R.card.choose 2 : ℚ) - E.card) / n.choose 2 +
        ((tri R E).card : ℚ) / n.choose 3 := by
  let S := (univ \ R).powersetCard 1
  let P := R.powersetCard 2 \ E
  have hS : ∀ X ∈ S, X.card = 1 := fun _ h ↦ (mem_powersetCard.mp h).2
  have hP : ∀ X ∈ P, X.card = 2 :=
    fun _ h ↦ (mem_powersetCard.mp (mem_sdiff.mp h).1).2
  have hT : ∀ X ∈ tri R E, X.card = 3 :=
    fun _ h ↦ (mem_powersetCard.mp (mem_filter.mp h).1).2
  have dSP : Disjoint S P := disjoint_left.mpr fun X hs hp ↦ by
    have := hS X hs
    have := hP X hp
    omega
  have dT : Disjoint (S ∪ P) (tri R E) := disjoint_left.mpr fun X hx ht ↦ by
    have := hT X ht
    rcases mem_union.mp hx with hs | hp
    · have := hS X hs
      omega
    · have := hP X hp
      omega
  have he := card_le_card hE
  rw [card_powersetCard] at he
  change weight ((S ∪ P) ∪ tri R E) = _
  unfold weight
  rw [sum_union dT, sum_union dSP]
  change weight S + weight P + weight (tri R E) = _
  rw [weight_uniform hS, weight_uniform hP, weight_uniform hT]
  dsimp [S, P]
  rw [card_powersetCard, Nat.choose_one_right, card_sdiff_of_subset (subset_univ R),
    card_univ, Fintype.card_fin, Nat.cast_sub (show R.card ≤ n by simpa using R.card_le_univ),
    Nat.choose_one_right, card_sdiff_of_subset hE, card_powersetCard, Nat.cast_sub he]

/-- The cubic denominator in rank three. -/
theorem cast_choose_three95 (hn : 3 ≤ n) :
    (n.choose 3 : ℚ) = n * ((n : ℚ)-1) * ((n : ℚ)-2) / 6 := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (Nat.choose_succ_right_eq n 2)
  change (↑(n.choose 3 * 3) : ℚ) = ↑(n.choose 2 * (n - 2)) at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_choose_two] at h
  norm_num at h
  linarith

/-- Eight times the centered energy in (2), with t remaining vertices. -/
def eightE (n t e T : ℤ) : ℤ :=
  2*(n-2)*(n*(n-1)-2*(n-t)*t) - 8*((n-2)*e-3*T)

/-- The positive denominator used to compare centered energies. -/
def denom95 (n : ℕ) : ℚ := 4 * n * ((n : ℚ)-1) * ((n : ℚ)-2)

theorem denom95_pos (hn : 3 ≤ n) : 0 < denom95 n := by
  have h : (3 : ℚ) ≤ n := by exact_mod_cast hn
  unfold denom95
  exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)

/-- Equation (2), clearing denominators only after computing the rank weights. -/
theorem weight_eightE (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2) :
    denom95 n * (weight (fromGraph R E) - 1/2) =
      (eightE n R.card E.card (tri R E).card : ℚ) := by
  have h : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℚ) ≠ 0 := by linarith
  have h1 : (n : ℚ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℚ) - 2 ≠ 0 := by linarith
  rw [weight_fromGraph hE, Nat.cast_choose_two, Nat.cast_choose_two, cast_choose_three95 hn]
  unfold denom95 eightE
  push_cast
  field_simp
  ring

/-- The advertised minimum has centered integer value -B. -/
theorem minimum_eightE (hn : 3 ≤ n) :
    denom95 n * (minimum95 n - 1/2) = ((-Bval n : ℤ) : ℚ) := by
  change denom95 n * (1/2 - (Bval n : ℚ) / denom95 n - 1/2) = _
  have hd := (denom95_pos hn).ne'
  push_cast
  field_simp
  ring

/-- Scaling the difference preserves all comparisons for n ≥ 3. -/
theorem weight_difference (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2) :
    denom95 n * (weight (fromGraph R E) - minimum95 n) =
      ((eightE n R.card E.card (tri R E).card - -Bval n : ℤ) : ℚ) := by
  rw [Int.cast_sub, ← weight_eightE hn hE, ← minimum_eightE hn]
  ring

/-- Exact lower-bound comparison. -/
theorem minimum_le_weight_iff (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2) :
    minimum95 n ≤ weight (fromGraph R E) ↔ -Bval n ≤ eightE n R.card E.card (tri R E).card := by
  rw [← mul_le_mul_iff_right₀ (denom95_pos hn), ← sub_le_sub_iff_right (denom95 n * (1/2)),
    ← mul_sub, ← mul_sub, minimum_eightE hn, weight_eightE hn hE]
  exact_mod_cast Iff.rfl

/-- Exact comparison for a competitor. -/
theorem weight_le_minimum_iff (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2) :
    weight (fromGraph R E) ≤ minimum95 n ↔ eightE n R.card E.card (tri R E).card ≤ -Bval n := by
  rw [← mul_le_mul_iff_right₀ (denom95_pos hn), ← sub_le_sub_iff_right (denom95 n * (1/2)),
    ← mul_sub, ← mul_sub, minimum_eightE hn, weight_eightE hn hE]
  exact_mod_cast Iff.rfl

/-- Exact equality comparison. -/
theorem weight_eq_minimum_iff (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2) :
    weight (fromGraph R E) = minimum95 n ↔ eightE n R.card E.card (tri R E).card = -Bval n := by
  rw [le_antisymm_iff, weight_le_minimum_iff hn hE, minimum_le_weight_iff hn hE,
    ← le_antisymm_iff]

/-- Identification of the piecewise numerator with the optimized residual score. -/
theorem neg_Bval_eq_best (n : ℤ) : -Bval n = -n^2 + 6*n + best n := by
  unfold Bval best
  split_ifs <;> ring

/-- The finite-size competitor threshold (4) follows without solving the graph problem. -/
theorem eightE_competitor (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2)
    (hw : weight (fromGraph R E) ≤ minimum95 n) :
    eightE n R.card E.card (tri R E).card ≤ -(n : ℤ)^2 + 8*n := by
  apply ((weight_le_minimum_iff hn hE).mp hw).trans
  rw [neg_Bval_eq_best]
  unfold best
  split_ifs <;> omega


/-- A graph with no remaining vertices gives exactly the full rank-one family. -/
theorem weight_no_remaining (hn : 3 ≤ n) (hE : E ⊆ R.powersetCard 2) (ht : R.card = 0) :
    weight (fromGraph R E) = 1 := by
  have he := card_le_card hE
  have hT : (tri R E).card ≤ (R.powersetCard 3).card := card_le_card (filter_subset _ _)
  rw [card_powersetCard, ht] at he hT
  have he0 : E.card = 0 := Nat.eq_zero_of_le_zero (by simpa using he)
  have hT0 : (tri R E).card = 0 := Nat.eq_zero_of_le_zero (by simpa using hT)
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [weight_fromGraph hE, ht, he0, hT0]
  simp [h0]

/-- The empty set, if present in an eligible family, forces weight one. -/
theorem weight_contains_empty {F : Family n} (hF : Eligible F) (he : ∅ ∈ F) :
    weight F = 1 := by
  have hf : F = {∅} := by
    ext X
    rw [mem_singleton]
    exact ⟨fun hx ↦ (hF.2.1 ∅ he X hx (empty_subset _)).symm, fun hx ↦ hx.symm ▸ he⟩
  simp [hf, weight]

/-- In particular neither weight-one family competes at the stated threshold. -/
theorem minimum95_lt_half (hn : 10000 ≤ n) : minimum95 n < 1/2 := by
  have h : (10000 : ℤ) ≤ n := by exact_mod_cast hn
  have hb : 0 < Bval n := by
    have hsq := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
    rw [← neg_neg (Bval n), neg_Bval_eq_best, sq]
    unfold best
    split_ifs <;> omega
  have hb' : (0 : ℚ) < Bval n := by exact_mod_cast hb
  exact sub_lt_self _ (div_pos hb' (denom95_pos (by omega : 3 ≤ n)))

/-- Equation (3), with the edge and triangle counts of a template. -/
theorem eightE_template (n a b k p : ℤ) (hk : 2*k = a+p) :
    eightE n (a+b) (a*b+k) (b*k) = -n^2 + 6*n + score n (n-a-b) (a-b) p := by
  rw [← expansion]
  have hp : p = 2*k-a := by omega
  rw [hp]
  unfold eightE
  ring

/-- Template comparison, stated with the counts needed from the graph. -/
theorem weight_template {a b k p : ℤ} (hn : 10000 ≤ n) (hE : E ⊆ R.powersetCard 2)
    (ht : (R.card : ℤ) = a+b) (he : (E.card : ℤ) = a*b+k)
    (hT : ((tri R E).card : ℤ) = b*k) (hk : 2*k = a+p) (hp : p = a%2) :
    minimum95 n ≤ weight (fromGraph R E) ∧
      (weight (fromGraph R E) = minimum95 n ↔ winner n (n-a-b) (a-b) p) := by
  have hn' : 3 ≤ n := by omega
  have hR : R.card ≤ n := by simpa using R.card_le_univ
  have hc := classify n (n-a-b) (a-b) p (by omega) (by omega) (by omega) (by omega)
  rw [minimum_le_weight_iff hn' hE, weight_eq_minimum_iff hn' hE, ht, he, hT,
    eightE_template _ _ _ _ p hk, neg_Bval_eq_best]
  exact ⟨add_le_add_right hc.1 _, (add_right_inj _).trans (eq_comm.trans hc.2)⟩

end RankThree95
