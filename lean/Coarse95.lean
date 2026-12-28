import Delta95
import Structure95

/-! The cut cost and a first bound on the number of internal edges. -/

namespace RankThree95
open Finset
variable {n : ℕ} {A B R : Finset (Fin n)} {E : Family n}

/-- The excess in (9) over the complete bipartite graph on the same two sides. -/
def cost95 (n a b e T : ℤ) : ℤ := (n-2)*(a*b-e) + 3*T

/-- Equation (9) in integral form. -/
theorem cost95_identity (n a b e T : ℤ) :
    eightE n (a+b) e T =
      2*(n-2)*((n-a-b)^2-n+(a-b)^2) + 8*cost95 n a b e T := by
  unfold eightE cost95
  ring

theorem cost95_upper (n a b e T : ℤ) (hn : 10000 ≤ n)
    (hw : eightE n (a+b) e T ≤ -n^2 + 8*n) :
    1000*cost95 n a b e T ≤ 126*n^2 := by
  rw [cost95_identity] at hw
  have hs := mul_nonneg (show 0 ≤ n-2 by omega) (sq_nonneg (n-a-b))
  have hr := mul_nonneg (show 0 ≤ n-2 by omega) (sq_nonneg (a-b))
  have h2 := mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  linarith

/-- The bound (10) holds for any competing graph and any cut. -/
theorem cost95_le (h : IsMaxCut R E A B) (hE : E ⊆ R.powersetCard 2) (hn : 10000 ≤ n)
    (hw : weight (fromGraph R E) ≤ minimum95 n) :
    1000 * cost95 n A.card B.card E.card (tri R E).card ≤ 126*(n : ℤ)^2 := by
  have ht : R.card = A.card + B.card := h.union ▸ card_union_of_disjoint h.disj
  have h8 := eightE_competitor (by omega) hE hw
  rw [ht, Nat.cast_add] at h8
  exact cost95_upper _ _ _ _ _ (by omega) h8

/-- Lower bound with the internal triangle term and the full degree-product charge. -/
theorem cost95_lower (n a b e T m k l I D : ℤ)
    (he : e + m = a*b + k + l) (ht : b*k + a*l + I ≤ T + D) :
    (n-2)*m + (3*b-(n-2))*k + (3*a-(n-2))*l + 3*I - 3*D ≤ cost95 n a b e T := by
  unfold cost95
  have h := congrArg (fun z : ℤ ↦ (n-2)*z) he
  linarith

/-- A coarse bound suffices, charging each endpoint at most 0.52n per missing edge. -/
theorem coarse_charge95 (h : IsMaxCut R E A B) (ha : 100*A.card ≤ 52*n)
    (hb : 100*B.card ≤ 52*n) :
    1000 * (∑ x ∈ R, incidence (cross A B \ E) x * internalD A B E x) ≤
      1040 * n * (cross A B \ E).card := by
  have hm : cross A B \ E ⊆ R.powersetCard 2 := by
    intro Y hy
    rw [← h.union]
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).1
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ R, (520*n) * incidence (cross A B \ E) x := by
      refine sum_le_sum fun x hx ↦ ?_
      have hc := internal_cap h ha hb x hx
      have hl : 1000 * internalD A B E x ≤ 520*n := by omega
      rw [Nat.mul_comm (incidence _ x), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hl
    _ = _ := by rw [← mul_sum, uniform_incidence_sum hm]; ring

/-- Numerical implication from the three cut bounds. -/
theorem coarse_bound95 (n a b e T m k l D : ℤ) (hn : 10000 ≤ n)
    (ha : 48*n ≤ 100*a) (hb : 48*n ≤ 100*b) (hm : m ≤ 2*n)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (he : e + m = a*b + k + l)
    (ht : b*k + a*l ≤ T + D) (hd : 1000*D ≤ 1040*n*m)
    (hc : 1000*cost95 n a b e T ≤ 126*n^2) : k+l ≤ 10*n := by
  have hw := cost95_lower n a b e T m k l 0 D he (by omega)
  have h1 := mul_le_mul_of_nonneg_right ha hl
  have h2 := mul_le_mul_of_nonneg_right hb hk
  have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ n by omega)
  have h4 := mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  by_contra! hh
  have h5 := mul_lt_mul_of_pos_left hh (show 0 < n by omega)
  linarith

/-- The internal edge bound for a maximum cut of an arbitrary competing graph. -/
theorem coarse_internal (h : IsMaxCut R E A B) (hE : E ⊆ R.powersetCard 2) (hn : 10000 ≤ n)
    (hw : weight (fromGraph R E) ≤ minimum95 n) :
    (A.powersetCard 2 ∩ E).card + (B.powersetCard 2 ∩ E).card ≤ 10*n := by
  obtain ⟨hs, ht, hq⟩ := competitor_q hn hE hw
  obtain ⟨hm, ⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := h.balance_of_Q hE hn hs ht hq
  have hm' := sq_nonneg ((A.card : ℤ) - B.card)
  have htri := cut_triangles_le h.disj h.union E
  have hch := coarse_charge95 h ha' hb'
  let D := ∑ x ∈ R, incidence (cross A B \ E) x * internalD A B E x
  change B.card * (A.powersetCard 2 ∩ E).card + A.card * (B.powersetCard 2 ∩ E).card ≤
    (tri R E).card + D at htri
  change 1000 * D ≤ 1040*n*(cross A B \ E).card at hch
  have hh := coarse_bound95 n A.card B.card E.card (tri R E).card (cross A B \ E).card
    (A.powersetCard 2 ∩ E).card (B.powersetCard 2 ∩ E).card D
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast cut_edge_count h.disj h.union hE)
    (by exact_mod_cast htri) (by exact_mod_cast hch) (cost95_le h hE hn hw)
  exact_mod_cast hh

end RankThree95
