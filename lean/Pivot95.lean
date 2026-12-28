import Cut95
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The neighborhood cut and its injection into triples with exactly one edge. -/

namespace RankThree95
open Finset
variable {n : ℕ} {R : Finset (Fin n)} {E : Family n} {v a b : Fin n}

/-- Triples spanning precisely one edge of the graph. -/
def singles (R : Finset (Fin n)) (E : Family n) : Family n :=
  (R.powersetCard 3).filter fun X ↦ (X.powersetCard 2 ∩ E).card = 1

/-- Open neighborhood of the chosen pivot. -/
def neighbors (R : Finset (Fin n)) (E : Family n) (v : Fin n) : Finset (Fin n) :=
  R.filter fun w ↦ w ≠ v ∧ {v,w} ∈ E

/-- Count incidences of any uniform set family over its vertex set. -/
theorem uniform_incidence_sum {k : ℕ} (hE : E ⊆ R.powersetCard k) :
    ∑ x ∈ R, incidence E x = k * E.card := by
  unfold incidence
  simp_rw [card_eq_sum_ones (E.filter _), sum_filter]
  rw [sum_comm, Nat.mul_comm]
  refine sum_const_nat ?_
  intro X hx
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hE hx)
  have hf : R.filter (fun x ↦ x ∈ X) = X := by
    ext x
    exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hs h, h⟩⟩
  rw [← sum_filter, hf, ← card_eq_sum_ones, hc]

/-- Each triple with exactly one edge contributes at its three vertices. -/
theorem singles_incidence_sum (R : Finset (Fin n)) (E : Family n) :
    ∑ v ∈ R, incidence (singles R E) v = 3 * (singles R E).card :=
  uniform_incidence_sum (filter_subset _ _)

/-- The cardinality of the pivot's neighborhood equals its graph degree. -/
theorem card_neighbors (hE : E ⊆ R.powersetCard 2) (v : Fin n) :
    (neighbors R E v).card = incidence E v := by
  unfold incidence
  refine card_bij (fun w _ ↦ {v,w}) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2.2, by simp⟩
  · intro y hy z _ he
    have hm : y ∈ ({v,z} : Finset _) := he ▸ (by simp : y ∈ ({v,y} : Finset _))
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_filter.mp hy).2.1)
  · intro X hX
    obtain ⟨he, hv⟩ := mem_filter.mp hX
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hE he)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, mem_filter.mpr ⟨hs (by simp), hab.symm, he⟩, rfl⟩
    · exact ⟨a, mem_filter.mpr ⟨hs (by simp), hab, (pair_comm a v) ▸ he⟩, pair_comm _ _⟩

theorem pair_in_triple {Y : Finset (Fin n)}
    (hy : Y ∈ ({v,a,b} : Finset _).powersetCard 2) :
    Y = {v,a} ∨ Y = {v,b} ∨ Y = {a,b} := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hy
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hs
  rcases hs with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
    first | exact (hxy rfl).elim | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl) | exact Or.inl (pair_comm _ _)
          | exact Or.inr (Or.inl (pair_comm _ _)) | exact Or.inr (Or.inr (pair_comm _ _))

theorem pivot_pair (hv : v ∈ R) (ha : a ∈ neighbors R E v)
    (hb : b ∈ R \ neighbors R E v) (he : ({a,b} : Finset _) ∉ E) :
    v ∉ ({a,b} : Finset _) ∧ ({v,a,b} : Finset _) ∈ singles R E := by
  obtain ⟨haR, hav, hva⟩ := mem_filter.mp ha
  obtain ⟨hbR, hb'⟩ := mem_sdiff.mp hb
  have hab : a ≠ b := by
    rintro rfl
    exact hb' (mem_filter.mpr ⟨haR, hav, hva⟩)
  have hvb : v ≠ b := by
    rintro rfl
    exact he (by rw [pair_comm]; exact hva)
  have hne : ({v,b} : Finset _) ∉ E :=
    fun h ↦ hb' (mem_filter.mpr ⟨hbR, hvb.symm, h⟩)
  refine ⟨by simp [hav.symm, hvb], mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff, singleton_subset_iff, hv, haR, hbR],
     card_eq_three.mpr ⟨v,a,b,hav.symm,hvb,hab,rfl⟩⟩, ?_⟩⟩
  refine card_eq_one.mpr ⟨{v,a}, ?_⟩
  ext Y
  rw [mem_singleton, mem_inter]
  constructor
  · rintro ⟨hy, hyE⟩
    exact (pair_in_triple hy).resolve_right (by
      rintro (rfl | rfl)
      · exact hne hyE
      · exact he hyE)
  · rintro rfl
    exact ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, singleton_subset_iff],
      card_eq_two.mpr ⟨v, a, hav.symm, rfl⟩⟩, hva⟩

/-- A missing crossing pair yields a distinct one-edge triple through the pivot. -/
theorem pivot_missing (hv : v ∈ R) (E : Family n) :
    (cross (neighbors R E v) (R \ neighbors R E v) \ E).card ≤ incidence (singles R E) v := by
  let M := cross (neighbors R E v) (R \ neighbors R E v) \ E
  have aux {Y} (hY : Y ∈ M) : v ∉ Y ∧ insert v Y ∈ singles R E := by
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hY
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_cross_iff disjoint_sdiff).mp hc
    exact pivot_pair hv ha hb hn
  unfold incidence
  apply card_le_card_of_injOn (insert v)
  · intro Y hY
    exact mem_filter.mpr ⟨(aux hY).2, mem_insert_self _ _⟩
  · intro Y hY Z hZ h
    have h' := congrArg (fun W : Finset (Fin n) ↦ W.erase v) h
    simpa only [erase_insert (aux hY).1, erase_insert (aux hZ).1] using h'

/-- The maximum-cut defect is bounded by the pivot degree error and local triple count. -/
theorem IsMaxCut.pivot {A B : Finset (Fin n)} (h : IsMaxCut R E A B)
    (hE : E ⊆ R.powersetCard 2) (hv : v ∈ R) :
    4 * ((cross A B \ E).card : ℤ) + ((A.card : ℤ) - B.card)^2 ≤
      4 * (incidence (singles R E) v : ℤ) + (2 * (incidence E v : ℤ) - R.card)^2 := by
  have hd : Disjoint (neighbors R E v) (R \ neighbors R E v) := disjoint_sdiff
  have hu : neighbors R E v ∪ (R \ neighbors R E v) = R := union_sdiff_of_subset (filter_subset _ _)
  apply h.defect_le hd hu
  rw [← cut_identity hd hu]
  have hc : R.card = (neighbors R E v).card + (R \ neighbors R E v).card :=
    (congrArg Finset.card hu.symm).trans (card_union_of_disjoint hd)
  have he : ((neighbors R E v).card : ℤ) - (R \ neighbors R E v).card =
      2 * (incidence E v : ℤ) - R.card := by
    rw [← card_neighbors hE]
    omega
  rw [he]
  have hm := pivot_missing hv E
  omega

end RankThree95
