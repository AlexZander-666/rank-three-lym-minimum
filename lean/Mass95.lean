import Charges95
import Structure95

/-! High-vertex mass bounds and recovery of the graph in the equality case. -/

namespace RankThree95
open Finset
variable {n : ℕ} {A B R : Finset (Fin n)} {M E : Family n}

/-- The total internal degree controls the number of high vertices.
A nonzero high mass is already at least one threshold unit. -/
theorem high_data (hn : 10000 ≤ n) (u : Fin n → ℕ) (R : Finset (Fin n))
    (h : ∑ x ∈ R, u x ≤ 20 * n) :
    (chargeHigh R u).card ≤ 200 ∧
    ((∑ x ∈ chargeHigh R u, u x) = 0 ∨ n ≤ 10 * ∑ x ∈ chargeHigh R u, u x) := by
  have hm := chargeHigh_mass R u
  have hs : ∑ x ∈ chargeHigh R u, u x ≤ ∑ x ∈ R, u x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    omega
  · by_cases hz : (chargeHigh R u).card = 0
    · left
      rw [card_eq_zero.mp hz, sum_empty]
    · right
      exact (Nat.le_mul_of_pos_right n (by omega : 0 < (chargeHigh R u).card)).trans hm

/-- When the high mass vanishes, every missing pair is low at both endpoints. -/
theorem low_all (hn : 10000 ≤ n) (u : Fin n → ℕ) (hM : M ⊆ R.powersetCard 2)
    (hw : (∑ x ∈ chargeHigh R u, u x) = 0) : M.card = (lowPairs M u).card := by
  have hm := chargeHigh_mass R u
  have hh : (chargeHigh R u).card = 0 := by
    rw [hw, Nat.mul_zero] at hm
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hm)).resolve_left (by omega)
  have he : lowPairs M u = M := by
    refine filter_true_of_mem ?_
    intro Y hY x hx
    by_contra! h
    have hmem : x ∈ chargeHigh R u :=
      mem_filter.mpr ⟨(mem_powersetCard.mp (hM hY)).1 hx, h⟩
    exact (card_pos.mpr ⟨x, hmem⟩).ne' hh
  rw [he]

/-- If all cross pairs are present and the second side has no edges, only the
edges in the first side need to be specified. -/
theorem recovered_graph (h : IsMaxCut R E A B) (hE : E ⊆ R.powersetCard 2)
    (hm : (cross A B \ E).card = 0) (hb : (B.powersetCard 2 ∩ E).card = 0) :
    E = cross A B ∪ (A.powersetCard 2 ∩ E) := by
  rw [← h.union] at hE
  have hc : cross A B ⊆ E := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hm)
  ext Y
  rw [mem_union, mem_inter]
  constructor
  · intro hy
    by_cases ha : Y ∈ A.powersetCard 2
    · exact Or.inr ⟨ha, hy⟩
    · have hnb : Y ∉ B.powersetCard 2 := fun hby ↦
        (card_pos.mpr ⟨Y, mem_inter.mpr ⟨hby, hy⟩⟩).ne' hb
      exact Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hE hy, ha⟩, hnb⟩)
  · exact fun he ↦ he.elim (fun h ↦ hc h) And.right

end RankThree95
