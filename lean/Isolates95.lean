import Structure95
namespace RankThree95
open Finset
variable {n : ℕ} {A B R : Finset (Fin n)} {E D : Family n}
def zeros (A : Finset (Fin n)) (u : Fin n → ℕ) := A.filter fun x ↦ u x = 0

theorem zero_pair_absent (h : IsMaxCut R E A B) (hc : covered R E)
    {x y : Fin n} (hx : x ∈ A) (hy : y ∈ B)
    (hx0 : internalD A B E x = 0) (hy0 : internalD A B E y = 0) :
    ({x,y} : Finset _) ∉ E := by
  intro he
  obtain ⟨T, hT, hs⟩ := hc.2 _ he
  obtain ⟨ht, ht3, hall⟩ := mem_tri_iff.mp hT
  have hxy : x ≠ y := by rintro rfl; exact disjoint_left.mp h.disj hx hy
  have h2 : ({x,y} : Finset _).card = 2 := by simp [hxy]
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (show ({x,y} : Finset _).card < T.card by omega)
  simp only [mem_insert, mem_singleton, not_or] at hz'
  have hzr := ht hz
  rw [← h.union] at hzr
  rcases mem_union.mp hzr with hzA | hzB
  · have hp : 0 < incidence (A.powersetCard 2 ∩ E) x := by
      refine card_pos.mpr ⟨{z,x}, mem_filter.mpr ⟨mem_inter.mpr ⟨?_, hall ?_⟩, by simp⟩⟩
      · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff, singleton_subset_iff, hzA,hx], by simp [hz'.1]⟩
      · have hxt := hs (show x ∈ ({x,y} : Finset _) by simp)
        exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff, singleton_subset_iff,hz,hxt], by simp [hz'.1]⟩
    unfold internalD at hx0
    omega
  · have hp : 0 < incidence (B.powersetCard 2 ∩ E) y := by
      refine card_pos.mpr ⟨{z,y}, mem_filter.mpr ⟨mem_inter.mpr ⟨?_, hall ?_⟩, by simp⟩⟩
      · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff, singleton_subset_iff,hzB,hy], by simp [hz'.2]⟩
      · have hyt := hs (show y ∈ ({x,y} : Finset _) by simp)
        exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff, singleton_subset_iff,hz,hyt], by simp [hz'.2]⟩
    unfold internalD at hy0
    omega

theorem zero_count (h : IsMaxCut R E A B) (hc : covered R E) (u : Fin n → ℕ)
    (hu : u = internalD A B E) :
    (zeros A u).card * (zeros B u).card ≤
      ((cross A B \ E).filter fun Y ↦ ∀ x ∈ Y, u x = 0).card := by
  have hd : Disjoint (zeros A u) (zeros B u) :=
    h.disj.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_cross hd]
  refine card_le_card ?_
  intro Y hY
  obtain ⟨x,hx,y,hy,rfl⟩ := (mem_cross_iff hd).mp hY
  obtain ⟨hxa,hx0⟩ := mem_filter.mp hx
  obtain ⟨hyb,hy0⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_cross_iff h.disj).mpr
    ⟨x,hxa,y,hyb,rfl⟩, zero_pair_absent h hc hxa hyb (by rw [← hu,hx0]) (by rw [← hu,hy0])⟩, ?_⟩
  simp [hx0,hy0]

theorem degree_surplus (h : IsMaxCut R E A B) (_hn : 10000 ≤ n) (u : Fin n → ℕ) :
    R.card + (∑ x ∈ R.filter (fun x ↦ n ≤ 10*u x), u x) ≤
    (∑ x ∈ R, u x) + (zeros A u).card + (zeros B u).card +
    (R.filter fun x ↦ n ≤ 10*u x).card := by
  have he : (zeros A u).card + (zeros B u).card = (zeros R u).card := by
    rw [← h.union]
    unfold zeros
    rw [filter_union, card_union_of_disjoint (h.disj.mono (filter_subset _ _) (filter_subset _ _))]
  rw [Nat.add_assoc (∑ x ∈ R, u x), he]
  unfold zeros
  simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  split_ifs <;> omega

theorem force_inside (h : IsMaxCut R E A B) (hz : (zeros A (internalD A B E)).card = 0)
    (hk : 2*(A.powersetCard 2 ∩ E).card = A.card+A.card%2) :
    inside A (A.powersetCard 2 ∩ E) := by
  refine positive_inside inter_subset_left (fun x hx ↦ ?_) hk
  rw [← internal_left h.disj hx]
  by_contra! h0
  have hm : x ∈ zeros A (internalD A B E) := mem_filter.mpr ⟨hx,by omega⟩
  have := card_pos.mpr ⟨x,hm⟩
  omega
end RankThree95
