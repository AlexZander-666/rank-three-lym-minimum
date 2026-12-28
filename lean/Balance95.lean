import Pivot95
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! From the integral bound on 16Q in (6) to the maximum-cut estimates in (7). -/

namespace RankThree95
open Finset
variable {n : ℕ} {R A B : Finset (Fin n)} {E : Family n}

theorem pivot_error (n t d : ℤ) (hn : 10000 ≤ n) (hs : (n-t)^2 ≤ n) :
    (2*d-t)^2 ≤ (4*d-n+2-t)^2 + 3*n := by
  have ha : (4*d-n+2-t)^2 + (n-t-2)^2 =
      2*(2*d-t)^2 + 2*(2*d-n+2)^2 := by grind
  have hb : (n-t-2)^2 + (n-t+2)^2 = 2*(n-t)^2 + 8 := by grind
  have hc := Int.sq_nonneg (n-t+2)
  have hd := Int.sq_nonneg (2*d-n+2)
  have he := Int.sq_nonneg (2*d-t)
  omega

theorem cancel_vertices (n t D : ℤ) (hn : 10000 ≤ n) (ht : 99*n ≤ 100*t)
    (hs : 1000*(t*D) ≤ 2016*n^2 + 1000*(t*(3*n))) : D ≤ 8*n := by
  by_contra h
  have hh := Int.mul_lt_mul_of_pos_left (show 8*n < D by omega) (show 0 < t by omega)
  have hu := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ n by omega)
  have h1 : t*(8*n) = 8*(t*n) := by grind
  have h2 : t*(3*n) = 3*(t*n) := by grind
  have h3 : 99*n*n = 99*n^2 := by grind
  have h4 : 100*t*n = 100*(t*n) := by grind
  have h5 := Int.sq_nonneg n
  omega

/-- Summing the pivot estimate over all vertices yields the defect bound of (7). -/
theorem IsMaxCut.defect_of_Q (h : IsMaxCut R E A B) (hE : E ⊆ R.powersetCard 2)
    (hn : 10000 ≤ n) (hs : ((n : ℤ) - R.card)^2 ≤ n) (ht : 99*n ≤ 100*R.card)
    (hq : 1000 * (16 * ((singles R E).card : ℤ) +
      ∑ x ∈ R, (4*(incidence E x : ℤ) - n + 2 - R.card)^2) ≤ 2016 * (n : ℤ)^2) :
    4 * ((cross A B \ E).card : ℤ) + ((A.card : ℤ) - B.card)^2 ≤ 8 * (n : ℤ) := by
  let D := 4 * ((cross A B \ E).card : ℤ) + ((A.card : ℤ) - B.card)^2
  have hn' : 10000 ≤ (n : ℤ) := by omega
  have ht' : 99*(n : ℤ) ≤ 100*R.card := by omega
  apply cancel_vertices n R.card D hn' ht'
  have total : ∑ _ ∈ R, D ≤ ∑ x ∈ R,
      (4 * (incidence (singles R E) x : ℤ) +
      (4*(incidence E x : ℤ) - n + 2 - R.card)^2 + 3*(n : ℤ)) := by
    apply sum_le_sum
    intro x hx
    have h1 := h.pivot hE hx
    have h2 := pivot_error n R.card (incidence E x) hn' hs
    unfold D
    omega
  have hP : ∑ x ∈ R, (incidence (singles R E) x : ℤ) = 3 * ((singles R E).card : ℤ) := by
    rw [← Nat.cast_sum, singles_incidence_sum, Nat.cast_mul, Nat.cast_ofNat]
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, hP,
      sum_const, nsmul_eq_mul] at total
  omega

/-- The defect and both side-size estimates of (7) for any maximum cut. -/
theorem IsMaxCut.balance_of_Q (h : IsMaxCut R E A B) (hE : E ⊆ R.powersetCard 2)
    (hn : 10000 ≤ n) (hs : ((n : ℤ) - R.card)^2 ≤ n) (ht : 99*n ≤ 100*R.card)
    (hq : 1000 * (16 * ((singles R E).card : ℤ) +
      ∑ x ∈ R, (4*(incidence E x : ℤ) - n + 2 - R.card)^2) ≤ 2016 * (n : ℤ)^2) :
    (4 * ((cross A B \ E).card : ℤ) + ((A.card : ℤ) - B.card)^2 ≤ 8 * (n : ℤ)) ∧
    (48*n ≤ 100*A.card ∧ 100*A.card ≤ 52*n) ∧
      (48*n ≤ 100*B.card ∧ 100*B.card ≤ 52*n) := by
  have hd := h.defect_of_Q hE hn hs ht hq
  exact ⟨hd, cut_balance h.disj h.union hn ht (by omega)⟩

end RankThree95
