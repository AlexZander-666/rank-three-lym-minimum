import Cut95
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting edges and bounding the triangle deficit across an arbitrary cut. -/

namespace RankThree95
open Finset
variable {n : ℕ} {A B R e : Finset (Fin n)} {E : Family n} {x y : Fin n}

/-- Edge balance for an arbitrary partition, with missing crossing edges on the left. -/
theorem cut_edge_count (hd : Disjoint A B) (hu : A ∪ B = R) (hE : E ⊆ R.powersetCard 2) :
    E.card + (cross A B \ E).card =
      A.card * B.card + (A.powersetCard 2 ∩ E).card + (B.powersetCard 2 ∩ E).card := by
  have disj : Disjoint (A.powersetCard 2 ∩ E) (B.powersetCard 2 ∩ E) := by
    refine disjoint_left.mpr fun e ha hb ↦ ?_
    obtain ⟨hea, he2⟩ := mem_powersetCard.mp (mem_inter.mp ha).1
    have heb := (mem_powersetCard.mp (mem_inter.mp hb).1).1
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp hd (hea hz) (heb hz)
  have disj' : Disjoint ((A.powersetCard 2 ∩ E) ∪ (B.powersetCard 2 ∩ E)) (cross A B ∩ E) := by
    refine disjoint_left.mpr fun e he h ↦ ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (mem_inter.mp h).1
    exact (mem_union.mp he).elim (fun h ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h).1)
      (fun h ↦ h2 (mem_inter.mp h).1)
  have cover : ((A.powersetCard 2 ∩ E) ∪ (B.powersetCard 2 ∩ E)) ∪ (cross A B ∩ E) = E := by
    ext e
    simp only [mem_union, mem_inter, cross, mem_sdiff, hu]
    have he : e ∈ E → e ∈ R.powersetCard 2 := fun h ↦ hE h
    tauto
  have h1 := congrArg Finset.card cover
  rw [card_union_of_disjoint disj', card_union_of_disjoint disj] at h1
  have h2 := card_sdiff_add_card_inter (cross A B) E
  rw [card_cross hd] at h2
  omega

/-- Summing an endpoint cost over edges is equivalent to degree weighting. -/
theorem sum_edge_cost95 (hE : E ⊆ R.powersetCard 2) (w : Fin n → ℕ) :
    ∑ e ∈ E, ∑ x ∈ e, w x = ∑ x ∈ R, w x * incidence E x := by
  have hx (e : Finset (Fin n)) (he : e ∈ E) : R.filter (fun x ↦ x ∈ e) = e := by
    ext x
    exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_powersetCard.mp (hE he)).1 h, h⟩⟩
  calc
    _ = ∑ e ∈ E, ∑ x ∈ R, if x ∈ e then w x else 0 := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [← sum_filter, hx e he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
      rfl

/-- Missed opposite vertices at an endpoint are bounded by its missing degree. -/
theorem missing_opp_le95 (hd : Disjoint A B) (hx : x ∈ A) (E : Family n) :
    (B.filter fun y ↦ ({x,y} : Finset (Fin n)) ∉ E).card ≤ incidence (cross A B \ E) x := by
  unfold incidence
  refine card_le_card_of_injOn (fun y ↦ {x,y}) ?_ ?_
  · intro y hy
    obtain ⟨hyB, hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_cross_iff hd).mpr ⟨x,hx,y,hyB,rfl⟩, hxy⟩, by simp⟩
  · intro u hu v hv he
    have hux : u ≠ x := fun h ↦ disjoint_left.mp hd (h ▸ hx) (mem_filter.mp hu).1
    change ({x,u} : Finset (Fin n)) = {x,v} at he
    have h : u ∈ ({x,v} : Finset (Fin n)) := he ▸ (by simp : u ∈ ({x,u} : Finset (Fin n)))
    simpa [hux] using h

/-- Every good extension of an internal edge yields a triangle in the corresponding fiber. -/
theorem good_ext95 (hd : Disjoint A B) (hu : A ∪ B = R) (he : e ∈ A.powersetCard 2 ∩ E)
    (hy : y ∈ B) (hgood : ∀ x ∈ e, ({x,y} : Finset (Fin n)) ∈ E) :
    insert y e ∈ tri R E ∧ insert y e ∩ A = e := by
  obtain ⟨hea, he2⟩ := mem_powersetCard.mp (mem_inter.mp he).1
  have hyn : y ∉ A := fun h ↦ disjoint_left.mp hd h hy
  have hye : y ∉ e := fun h ↦ hyn (hea h)
  constructor
  · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← hu]
      exact insert_subset (mem_union_right _ hy) (hea.trans subset_union_left)
    · rw [card_insert_of_notMem hye, he2]
    · intro f hf
      obtain ⟨hs,h2⟩ := mem_powersetCard.mp hf
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp h2
      have hu' := mem_insert.mp (hs (show u ∈ ({u,v} : Finset _) by simp))
      have hv' := mem_insert.mp (hs (show v ∈ ({u,v} : Finset _) by simp))
      rcases hu' with rfl | hu'
      · rw [pair_comm]
        exact hgood v (hv'.resolve_left huv.symm)
      rcases hv' with rfl | hv'
      · exact hgood u hu'
      have hs' : ({u,v} : Finset _) ⊆ e := by
        simp [insert_subset_iff, singleton_subset_iff, hu', hv']
      rw [eq_of_subset_of_card_le hs' (by omega)]
      exact (mem_inter.mp he).2
  · ext x
    simp only [mem_inter, mem_insert]
    exact ⟨fun h ↦ h.1.resolve_left (fun hxy ↦ hyn (hxy ▸ h.2)), fun h ↦ ⟨Or.inr h, hea h⟩⟩

/-- Charge each failed extension to at least one missing incidence at an endpoint. -/
theorem edge_triangles_le95 (hd : Disjoint A B) (hu : A ∪ B = R)
    (he : e ∈ A.powersetCard 2 ∩ E) :
    B.card ≤ ((tri R E).filter fun X ↦ X ∩ A = e).card +
      ∑ x ∈ e, incidence (cross A B \ E) x := by
  obtain ⟨hea, he2⟩ := mem_powersetCard.mp (mem_inter.mp he).1
  let good (y : Fin n) := ∀ x ∈ e, ({x,y} : Finset (Fin n)) ∈ E
  have hgood : (B.filter good).card ≤ ((tri R E).filter fun X ↦ X ∩ A = e).card := by
    refine card_le_card_of_injOn (fun y ↦ insert y e) ?_ ?_
    · intro y hy
      exact mem_filter.mpr (good_ext95 hd hu he (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    · intro y hy z _ hyz
      have hye : y ∉ e := fun h ↦ disjoint_left.mp hd (hea h) (mem_filter.mp hy).1
      exact (insert_inj hye).mp hyz
  have hbad : (B.filter fun y ↦ ¬good y).card ≤ ∑ x ∈ e, incidence (cross A B \ E) x := by
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he2
    have huA := hea (show u ∈ ({u,v} : Finset _) by simp)
    have hvA := hea (show v ∈ ({u,v} : Finset _) by simp)
    let miss (x : Fin n) := B.filter fun y ↦ ({x,y} : Finset (Fin n)) ∉ E
    have sub : (B.filter fun y ↦ ¬good y) ⊆ miss u ∪ miss v := by
      intro y hy
      obtain ⟨hyB, hng⟩ := mem_filter.mp hy
      by_cases h : ({u,y} : Finset (Fin n)) ∈ E
      · refine mem_union_right _ (mem_filter.mpr ⟨hyB, fun h' ↦ hng ?_⟩)
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h
        · exact h'
      · exact mem_union_left _ (mem_filter.mpr ⟨hyB,h⟩)
    rw [sum_insert (by simpa using huv : u ∉ ({v} : Finset (Fin n))), sum_singleton]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (missing_opp_le95 hd huA E) (missing_opp_le95 hd hvA E)))
  exact (card_filter_add_card_filter_not good).symm.le.trans (Nat.add_le_add hgood hbad)

/-- One-sided triangle bound, grouping extant triangles by their internal edge. -/
theorem side_triangles_le95 (hd : Disjoint A B) (hu : A ∪ B = R) (E : Family n) :
    B.card * (A.powersetCard 2 ∩ E).card ≤
      ((tri R E).filter fun X ↦ X ∩ A ∈ A.powersetCard 2 ∩ E).card +
      ∑ x ∈ R, incidence (cross A B \ E) x * incidence (A.powersetCard 2 ∩ E) x := by
  have hsub : A.powersetCard 2 ∩ E ⊆ R.powersetCard 2 := by
    intro e he
    obtain ⟨hea,h2⟩ := mem_powersetCard.mp (mem_inter.mp he).1
    rw [← hu]
    exact mem_powersetCard.mpr ⟨hea.trans subset_union_left,h2⟩
  have h := sum_le_sum (s := A.powersetCard 2 ∩ E) (fun e he ↦ edge_triangles_le95 hd hu he)
  rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, sum_add_distrib,
    sum_card_fiberwise_eq_card_filter _ _ (fun X ↦ X ∩ A), sum_edge_cost95 hsub] at h
  exact h

/-- The triangles contained entirely on either side of a cut. -/
def internalTriangles95 (A B R : Finset (Fin n)) (E : Family n) : Family n :=
  (tri R E).filter fun X ↦ X ⊆ A ∨ X ⊆ B

/-- The bound (11) retains every internal triangle. Neither maximality nor coverage is used. -/
theorem cut_triangles_strong (hd : Disjoint A B) (hu : A ∪ B = R) (E : Family n) :
    B.card * (A.powersetCard 2 ∩ E).card + A.card * (B.powersetCard 2 ∩ E).card +
      (internalTriangles95 A B R E).card ≤
      (tri R E).card + ∑ x ∈ R, incidence (cross A B \ E) x *
        (incidence (A.powersetCard 2 ∩ E) x + incidence (B.powersetCard 2 ∩ E) x) := by
  let T (C : Finset (Fin n)) :=
    (tri R E).filter fun X ↦ X ∩ C ∈ C.powersetCard 2 ∩ E
  have ht {X C : Finset (Fin n)} (hx : X ∈ T C) :
      X ∈ tri R E ∧ X.card = 3 ∧ (X ∩ C).card = 2 := by
    obtain ⟨ht, hc⟩ := mem_filter.mp hx
    exact ⟨ht, (mem_powersetCard.mp (mem_filter.mp ht).1).2,
      (mem_powersetCard.mp (mem_inter.mp hc).1).2⟩
  have hab : Disjoint (T A) (T B) := by
    refine disjoint_left.mpr fun X ha hb ↦ ?_
    have h1 := (ht ha).2
    have h2 := (ht hb).2
    have h3 : Disjoint (X ∩ A) (X ∩ B) :=
      hd.mono inter_subset_right inter_subset_right
    have h4 : ((X ∩ A) ∪ (X ∩ B)).card ≤ X.card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint h3] at h4
    omega
  have hi : Disjoint (T A ∪ T B) (internalTriangles95 A B R E) := by
    refine disjoint_left.mpr fun X hx hy ↦ ?_
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨_, h3, h2⟩ := ht ha
      rcases (mem_filter.mp hy).2 with h | h
      · rw [inter_eq_left.mpr h] at h2
        omega
      · rw [disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h), card_empty] at h2
        omega
    · obtain ⟨_, h3, h2⟩ := ht hb
      rcases (mem_filter.mp hy).2 with h | h
      · rw [disjoint_iff_inter_eq_empty.mp (hd.mono_left h), card_empty] at h2
        omega
      · rw [inter_eq_left.mpr h] at h2
        omega
  have sub : (T A ∪ T B) ∪ internalTriangles95 A B R E ⊆ tri R E :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hc := card_le_card sub
  rw [card_union_of_disjoint hi, card_union_of_disjoint hab] at hc
  have h1 := side_triangles_le95 hd hu E
  have h2 := side_triangles_le95 hd.symm ((union_comm B A).trans hu) E
  rw [cross_swap B A] at h2
  dsimp [T] at hc
  simp_rw [Nat.mul_add, sum_add_distrib]
  omega

/-- Dropping the nonnegative internal triangle term gives the basic cut inequality. -/
theorem cut_triangles_le (hd : Disjoint A B) (hu : A ∪ B = R) (E : Family n) :
    B.card * (A.powersetCard 2 ∩ E).card + A.card * (B.powersetCard 2 ∩ E).card ≤
      (tri R E).card + ∑ x ∈ R, incidence (cross A B \ E) x *
        (incidence (A.powersetCard 2 ∩ E) x + incidence (B.powersetCard 2 ∩ E) x) :=
  (Nat.le_add_right _ _).trans (cut_triangles_strong hd hu E)

end RankThree95
