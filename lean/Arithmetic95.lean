import Init

/-! Exact integer arithmetic for the weighted graph proof of Problem 95.
The graph-to-arithmetic reduction is external to this file. -/

namespace RankThree95

/-- Scaled quadratic charge at a high endpoint of a missing edge. -/
theorem charge (n u m : Int) (hn : 0 ≤ n) (hu : 0 ≤ u)
    (cap : 1000 * (m + u) ≤ 520 * n) :
    max (3000 * u - 699 * n) 0 * m ≤ 190 * (n * u) := by
  by_cases h : 0 ≤ 3000 * u - 699 * n
  · rw [Int.max_eq_left h]
    have hcap : 1000 * m ≤ 520 * n - 1000 * u := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hcap h
    have h2 : (3000 * u - 699 * n) * (1000 * m) =
        1000 * ((3000 * u - 699 * n) * m) := by grind
    have h3 : 12 * (190000 * (n * u) - (3000 * u - 699 * n) * (520 * n - 1000 * u)) =
        (6000 * u - 2069 * n)^2 + 80999 * n^2 := by grind
    have h4 := Int.sq_nonneg (6000 * u - 2069 * n)
    have h5 := Int.sq_nonneg n
    omega
  · rw [Int.max_eq_right (by omega : 3000 * u - 699 * n ≤ 0), Int.zero_mul]
    have h0 := Int.mul_nonneg hn hu
    omega

/-- The payment for missing edges with two high endpoints, after cancelling n. -/
theorem doubleHigh (n H W : Int) (hn : 10000 ≤ n) (h0 : 0 ≤ H)
    (hh : H ≤ 200) (hw : n * H ≤ 10 * W) : 5 * (H * H) ≤ W := by
  have h1 := Int.mul_le_mul_of_nonneg_right hn h0
  have h2 := Int.mul_le_mul_of_nonneg_right hh h0
  grind

/-- There is a strictly positive margin per excess internal edge. -/
theorem margin (X W : Int) (hw : 0 ≤ W) (hx : 499 * W ≤ 1000 * X) :
    19 * X ≤ 440 * X - 210 * W := by omega

def lead (s r p : Int) := 2 * ((s - 1)^2 + r * (r - 1) + p)
def remCost (s r p : Int) := -s^2 - 4*s - 7*r^2 + 4*r + 2*p*(4-3*s-3*r)
def score (n s r p : Int) := n * lead s r p + remCost s r p

/-- The exact formula for eight times E on a template. -/
theorem expansion (n s r p : Int) :
    2*(n-2)*(s^2-n+r^2) + (n-3*s-3*r+4)*(n-s+r+2*p) =
      -n^2 + 6*n + score n s r p := by
  unfold score lead remCost
  grind

theorem remainder (s r p : Int) (hp : p = 0 ∨ p = 1) :
    -17 * lead s r p - 34 ≤ remCost s r p := by
  have h1 := Int.sq_nonneg (33*s-(36+3*p))
  have h2 := Int.sq_nonneg (27*r-(15+3*p))
  have h3 : 297 * (remCost s r p + 17 * lead s r p + 34) =
      9 * (33*s-(36+3*p))^2 + 11 * (27*r-(15+3*p))^2 + 6057 + 9360*p := by
    unfold remCost lead
    rcases hp with h | h <;> subst p <;> grind
  omega

theorem far (n s r p : Int) (hn : 10000 ≤ n) (hp : p = 0 ∨ p = 1)
    (hh : 4 ≤ lead s r p) : 2*n < score n s r p := by
  have h1 := remainder s r p hp
  have h2 := Int.mul_le_mul_of_nonneg_left hh (by omega : 0 ≤ n-17)
  simp only [Int.sub_mul] at h2
  unfold score
  omega

theorem near (s r p : Int) (hs : 0 ≤ s) (hp : p = 0 ∨ p = 1)
    (hh : lead s r p < 4) :
    (s = 0 ∨ s = 1 ∨ s = 2) ∧ (r = 0 ∨ r = 1) := by
  unfold lead at hh
  have h1 := Int.sq_nonneg (s-1)
  have h2 : 0 ≤ r*(r-1) := by
    by_cases hr : 1 ≤ r
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  constructor
  · by_cases h : 3 ≤ s
    · have h3 := Int.mul_nonneg (by omega : 0 ≤ s-3) (by omega : 0 ≤ s+1)
      have h4 : (s-3)*(s+1) = (s-1)^2-4 := by grind
      omega
    · omega
  · by_cases h : 2 ≤ r
    · have h3 := Int.mul_nonneg (by omega : 0 ≤ r-2) (by omega : 0 ≤ r+1)
      have h4 : (r-2)*(r+1) = r*(r-1)-2 := by grind
      omega
    · by_cases h' : r ≤ -1
      · have h3 := Int.mul_nonneg_of_nonpos_of_nonpos
          (by omega : r-2 ≤ 0) (by omega : r+1 ≤ 0)
        have h4 : (r-2)*(r+1) = r*(r-1)-2 := by grind
        omega
      · omega

end RankThree95

namespace RankThree95

/-- Minimum residual score after removing -n²+6n. -/
def best (n : Int) : Int :=
  if n%4 = 0 then -8 else if n%4 = 1 then -5 else if n%4 = 2 then 2*n-12 else 2*n-3

/-- Allowed equality rows. All range conditions on the two part sizes are external. -/
def winner (n s r p : Int) : Prop :=
  (n%4 = 0 ∧ s = 1 ∧ r = 1 ∧ p = 0) ∨
  (n%4 = 1 ∧ s = 1 ∧ r = 0 ∧ p = 0) ∨
  (n%4 = 2 ∧ ((s = 1 ∧ r = 1 ∧ p = 1) ∨ (s = 2 ∧ r = 0 ∧ p = 0))) ∨
  (n%4 = 3 ∧ ((s = 0 ∧ r = 1 ∧ p = 0) ∨ (s = 1 ∧ r = 0 ∧ p = 1)))

/-- The unrestricted integer relaxation has exactly the indicated winning rows. -/
theorem classify (n s r p : Int) (hn : 10000 ≤ n) (hs : 0 ≤ s)
    (hp : p = 0 ∨ p = 1) (hc : (n-s+r)%4 = 2*p) :
    best n ≤ score n s r p ∧ (best n = score n s r p ↔ winner n s r p) := by
  have hm : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  by_cases hh : 4 ≤ lead s r p
  · have hf := far n s r p hn hp hh
    have hb : best n ≤ 2*n := by
      rcases hm with h|h|h|h <;> simp [best,h] <;> omega
    have hw : ¬ winner n s r p := by
      intro w
      rcases w with ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,w⟩ | ⟨_,w⟩
      · revert hh; decide
      · revert hh; decide
      · rcases w with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> revert hh <;> decide
      · rcases w with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> revert hh <;> decide
    exact ⟨by omega, iff_of_false (by omega) hw⟩
  obtain ⟨ss,rr⟩ := near s r p hs hp (by omega)
  rcases ss with rfl | rfl | rfl <;> rcases rr with rfl | rfl <;>
    rcases hp with rfl | rfl <;> rcases hm with h|h|h|h <;>
    simp [best,score,lead,remCost,winner,h] at hh ⊢ <;> omega

end RankThree95
