import Arithmetic95
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RankThree95
/-- Equation (13), after summing the missing-edge charges. C is unscaled. -/
theorem oneSide (n t U V W H K C : ℤ) (hn : 10000 ≤ n) (ht : 99*n ≤ 100*t)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) (hh : 0 ≤ H) (hH : n*H ≤ 10*W)
    (hk : t-U-V+W-H ≤ 2*K)
    (hl : 440*n*K-210*n*W + 1000*(n-2)*U*V ≤ 1000*C)
    (hc : 1000*C ≤ 126*n^2) : U = 0 ∨ V = 0 := by
  by_contra h
  have hu' : 1 ≤ U := by omega
  have hv' : 1 ≤ V := by omega
  have huv : U+V ≤ 2*U*V := by nlinarith
  have hn' : 0 ≤ n := by omega
  have hH' : 1000*H ≤ W := by nlinarith
  have hp := Int.mul_nonneg hu hv
  have h1 := Int.mul_le_mul_of_nonneg_left hk hn'
  have h2 := Int.mul_le_mul_of_nonneg_left hH' hn'
  have h3 := Int.mul_le_mul_of_nonneg_left huv hn'
  have h4 := Int.mul_le_mul_of_nonneg_left ht hn'
  have h5 := Int.mul_le_mul_of_nonneg_right hn hp
  have h6 := Int.mul_nonneg hn' hw
  have h7 := Int.mul_nonneg hn' hh
  have h8 := Int.mul_le_mul_of_nonneg_right hn hn'
  linarith

/-- A parity correction of one unit cannot exhaust the high-degree surplus. -/
theorem highSurplus (n W H X : ℤ) (hn : 10000 ≤ n) (hh : 0 ≤ H)
    (hH : n*H ≤ 10*W) (hw : W = 0 ∨ n ≤ 10*W)
    (hx : 0 ≤ X) (hex : W-H-1 ≤ 2*X) : 499*W ≤ 1000*X := by
  have hh' := Int.mul_le_mul_of_nonneg_right hn hh
  omega

/-- Equation (14) and the simultaneous vanishing needed for the equality case. -/
theorem rigidity (n W H k l k₀ m mLL I C : ℤ)
    (hn : 10000 ≤ n) (hh : 0 ≤ H) (hH : n*H ≤ 10*W)
    (hw : W = 0 ∨ n ≤ 10*W) (hk : k₀ ≤ k) (hl : 0 ≤ l)
    (hex : W-H-1 ≤ 2*(k+l-k₀)) (hm : 0 ≤ mLL) (hi : 0 ≤ I)
    (hall : W = 0 → m = mLL)
    (hc : 440*n*(k+l-k₀)-210*n*W+399*n*mLL+3000*I ≤ 1000*C) :
    19*n*(k+l-k₀)+399*n*mLL+3000*I ≤ 1000*C ∧
    (C ≤ 0 → C = 0 ∧ k = k₀ ∧ l = 0 ∧ W = 0 ∧ m = 0 ∧ I = 0) := by
  have hn' : 0 ≤ n := by omega
  have hx : 0 ≤ k+l-k₀ := by omega
  have he := highSurplus n W H _ hn hh hH hw hx hex
  have ha := Int.mul_le_mul_of_nonneg_left (margin _ W (by omega) he) hn'
  have hb : 19*n*(k+l-k₀)+399*n*mLL+3000*I ≤ 1000*C := by linarith
  refine ⟨hb, fun h ↦ ?_⟩
  have h1 := Int.mul_le_mul_of_nonneg_right hn hx
  have h2 := Int.mul_le_mul_of_nonneg_right hn hm
  have h3 : k+l-k₀ + mLL + I ≤ 0 := by linarith
  have h4 := hall (by omega)
  have h5 : 0 ≤ C := by linarith
  omega

end RankThree95
