import Counts95
import Weight95
import Pivot95
import Margin95
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RankThree95
open Finset
variable {n : ℕ} {R : Finset (Fin n)} {E : Family n}

def q16 (R : Finset (Fin n)) (E : Family n) : ℤ :=
  16*(singles R E).card + ∑ x ∈ R, (4*(incidence E x : ℤ)-n+2-R.card)^2

theorem q16_nonneg (R : Finset (Fin n)) (E : Family n) : 0 ≤ q16 R E := by
  exact add_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem q16_identity (hE : E ⊆ R.powersetCard 2)
    (hc : (singles R E).card + ∑ x ∈ R, (incidence E x)^2 =
      R.card * E.card + 3*(tri R E).card) :
    2 * eightE n R.card E.card (tri R E).card =
    4*((n:ℤ)-2)*(((n:ℤ)-R.card)^2-n) - (R.card:ℤ)*((n:ℤ)-R.card-2)^2 + q16 R E := by
  have hd := uniform_incidence_sum hE
  have hd' : ∑ x ∈ R, (incidence E x : ℤ) = 2*(E.card:ℤ) := by exact_mod_cast hd
  have hc' : ((singles R E).card:ℤ) + ∑ x ∈ R, (incidence E x : ℤ)^2 =
      (R.card:ℤ) * E.card + 3*((tri R E).card:ℤ) := by exact_mod_cast hc
  have hu (x : Fin n) : (4*(incidence E x : ℤ)-n+2-R.card)^2 =
      16*(incidence E x : ℤ)^2 - (8*((n:ℤ)-2+R.card))*(incidence E x : ℤ)
      + ((n:ℤ)-2+R.card)^2 := by ring
  unfold q16 eightE
  simp_rw [hu, sum_add_distrib, sum_sub_distrib, ← mul_sum, hd', sum_const, nsmul_eq_mul]
  linarith only [hc']

theorem q16_bound (n t q v : ℤ) (hn : 10000 ≤ n) (ht : 0 ≤ t) (ht' : t ≤ n)
    (hq : 0 ≤ q) (hv : v ≤ -n^2+8*n)
    (hi : 2*v = 4*(n-2)*((n-t)^2-n) - t*(n-t-2)^2 + q) :
    (n-t)^2 ≤ n ∧ 99*n ≤ 100*t ∧ 1000*q ≤ 2016*n^2 := by
  have h1 := mul_le_mul_of_nonneg_right ht' (sq_nonneg (n-t-2))
  have h2 := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-t by omega)
  have h3 : q + (3*n-8)*(n-t)^2 ≤ 2*n^2+12*n := by linarith
  have h4 : 0 ≤ 3*n-8 := by omega
  have h5 := mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  have h6 : (n-t)^2 ≤ n := by
    by_contra! hh
    have h7 := mul_le_mul_of_nonneg_left hh.le h4
    linarith
  refine ⟨h6, ?_, ?_⟩
  · by_contra! hh
    have h8 := mul_pos (show 0 < 100*(n-t)-n by omega) (show 0 < 100*(n-t)+n by omega)
    linarith
  · have h7 := mul_nonneg h4 (sq_nonneg (n-t))
    linarith

theorem competitor_q (hn : 10000 ≤ n) (hE : E ⊆ R.powersetCard 2)
    (hw : weight (fromGraph R E) ≤ minimum95 n) :
    ((n:ℤ)-R.card)^2 ≤ n ∧ 99*n ≤ 100*R.card ∧ 1000*q16 R E ≤ 2016*(n:ℤ)^2 := by
  have ht : R.card ≤ n := by simpa using R.card_le_univ
  have hi := q16_identity hE (oneEdge_identity hE)
  obtain ⟨a,b,c⟩ := q16_bound _ _ _ _ (by exact_mod_cast hn) (by positivity)
    (by exact_mod_cast ht) (q16_nonneg R E) (eightE_competitor (by omega) hE hw) hi
  exact ⟨a, by exact_mod_cast b, c⟩

end RankThree95
