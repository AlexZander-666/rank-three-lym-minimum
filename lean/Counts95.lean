import Target95
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-! Double counting incidences and ordered pairs of distinct incident edges. -/

namespace RankThree95
open Finset
variable {n : ℕ} {R : Finset (Fin n)} {E : Family n}

theorem sum_filter_swap95 {α β : Type} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter (r a)).card = ∑ b ∈ t, (s.filter fun a ↦ r a b).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Incidence sum for any uniform family inside R. -/
theorem sum_incidence_uniform {k : ℕ} (hE : E ⊆ R.powersetCard k) :
    ∑ x ∈ R, incidence E x = k * E.card := by
  unfold incidence
  rw [sum_filter_swap95 R E (fun x Y ↦ x ∈ Y)]
  calc
    _ = ∑ _Y ∈ E, k := by
      refine sum_congr rfl fun Y hY ↦ ?_
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hE hY)
      have heq : R.filter (fun x ↦ x ∈ Y) = Y := by
        ext x
        exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
      rw [heq, hcard]
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Degree sum on the remaining vertices, including isolated vertices. -/
theorem sum_incidence_edges (hE : E ⊆ R.powersetCard 2) :
    ∑ x ∈ R, incidence E x = 2 * E.card := sum_incidence_uniform hE

/-- Induced edge family as a restriction of the edge set. -/
theorem induced_filter95 (hE : E ⊆ R.powersetCard 2) (X : Finset (Fin n)) :
    X.powersetCard 2 ∩ E = E.filter fun e ↦ e ⊆ X := by
  ext e
  simp only [mem_inter, mem_powersetCard, mem_filter]
  exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, (mem_powersetCard.mp (hE h.1)).2⟩, h.1⟩⟩

/-- Counting edge-triple incidences, with the two endpoints separately accounted for. -/
theorem sum_induced_edges95 (hE : E ⊆ R.powersetCard 2) :
    (∑ X ∈ R.powersetCard 3, (X.powersetCard 2 ∩ E).card) + 2 * E.card = R.card * E.card := by
  simp_rw [induced_filter95 hE]
  rw [sum_filter_swap95 _ E (fun X e ↦ e ⊆ X)]
  have h : ∑ _e ∈ E, 2 = 2 * E.card := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [← h, ← sum_add_distrib]
  calc
    _ = ∑ _e ∈ E, R.card := by
      refine sum_congr rfl fun e he ↦ ?_
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (hE he)
      have hle := card_le_card hsub
      rw [card_filter_powersetCard_subset _ _ _ hsub (by omega), hcard]
      change (R.card - 2).choose 1 + 2 = R.card
      rw [Nat.choose_one_right]
      omega
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- For distinct edges the number of common vertices equals the number of containing triples. -/
theorem edge_pair_count95 {e f : Finset (Fin n)} (he : e ∈ R.powersetCard 2)
    (hf : f ∈ R.powersetCard 2) (hne : e ≠ f) :
    (R.filter fun x ↦ x ∈ e ∩ f).card =
      ((R.powersetCard 3).filter fun X ↦ e ∪ f ⊆ X).card := by
  obtain ⟨her, he2⟩ := mem_powersetCard.mp he
  obtain ⟨hfr, hf2⟩ := mem_powersetCard.mp hf
  have hs : R.filter (fun x ↦ x ∈ e ∩ f) = e ∩ f := by
    ext x
    exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨her (mem_inter.mp h).1, h⟩⟩
  rw [hs]
  have hu : 3 ≤ (e ∪ f).card := by
    by_contra hu
    have heq := eq_of_subset_of_card_le (subset_union_left (s₁ := e) (s₂ := f)) (by omega)
    have hfq := eq_of_subset_of_card_le (subset_union_right (s₁ := e) (s₂ := f)) (by omega)
    exact hne (heq.trans hfq.symm)
  have hi := card_union_add_card_inter e f
  by_cases h : (e ∪ f).card = 3
  · rw [card_filter_powersetCard_subset _ _ _ (union_subset her hfr) h.le, h]
    simp only [Nat.sub_self, Nat.choose_zero_right]
    omega
  · have hempty : (R.powersetCard 3).filter (fun X ↦ e ∪ f ⊆ X) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨ht, hsub⟩ := mem_filter.mp hx
      have hx3 := (mem_powersetCard.mp ht).2
      have hle := card_le_card hsub
      omega
    rw [hempty, card_empty]
    omega

/-- Summing ordered wedges at their centers or over their containing triples agrees. -/
theorem sum_wedges95 (hE : E ⊆ R.powersetCard 2) :
    (∑ x ∈ R, (E.filter fun e ↦ x ∈ e).offDiag.card) =
      ∑ X ∈ R.powersetCard 3, (X.powersetCard 2 ∩ E).offDiag.card := by
  have hx (x : Fin n) : (E.filter fun e ↦ x ∈ e).offDiag =
      E.offDiag.filter fun p ↦ x ∈ p.1 ∩ p.2 := by
    ext p
    simp only [mem_offDiag, mem_filter, mem_inter]
    grind
  have hX (X : Finset (Fin n)) : (X.powersetCard 2 ∩ E).offDiag =
      E.offDiag.filter fun p ↦ p.1 ∪ p.2 ⊆ X := by
    rw [induced_filter95 hE]
    ext p
    simp only [mem_offDiag, mem_filter, union_subset_iff]
    grind
  simp_rw [hx, hX]
  rw [sum_filter_swap95 R E.offDiag (fun x p ↦ x ∈ p.1 ∩ p.2),
    sum_filter_swap95 (R.powersetCard 3) E.offDiag (fun X p ↦ p.1 ∪ p.2 ⊆ X)]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨he, hf, hne⟩ := mem_offDiag.mp hp
  exact edge_pair_count95 (hE he) (hE hf) hne

/-- Including the diagonal adds exactly the degree sum. -/
theorem sum_incidence_sq95 (hE : E ⊆ R.powersetCard 2) :
    (∑ x ∈ R, (incidence E x)^2) =
      (∑ X ∈ R.powersetCard 3, (X.powersetCard 2 ∩ E).offDiag.card) + 2 * E.card := by
  rw [← sum_wedges95 hE, ← sum_incidence_edges hE, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [offDiag_card, sq]
  unfold incidence
  apply (Nat.sub_add_cancel _).symm
  generalize (E.filter fun e ↦ x ∈ e).card = d
  cases d with
  | zero => simp
  | succ k => rw [Nat.mul_succ]; omega

/-- The local triple identity has just four cases, according to its number of edges. -/
theorem triple_identity95 (X : Finset (Fin n)) (E : Family n) (hX : X.card = 3) :
    (if (X.powersetCard 2 ∩ E).card = 1 then 1 else 0) + (X.powersetCard 2 ∩ E).offDiag.card =
      (X.powersetCard 2 ∩ E).card + (if X.powersetCard 2 ⊆ E then 3 else 0) := by
  have hh : (X.powersetCard 2).card = 3 := by rw [card_powersetCard, hX]; rfl
  have hl : X.powersetCard 2 ∩ E ⊆ X.powersetCard 2 := inter_subset_left
  have hle := card_le_card hl
  have hiff : X.powersetCard 2 ⊆ E ↔ (X.powersetCard 2 ∩ E).card = 3 := by
    constructor
    · intro h
      rw [inter_eq_left.mpr h, hh]
    · intro h
      exact (eq_of_subset_of_card_le hl (by omega)).symm.subset.trans inter_subset_right
  rw [offDiag_card, if_congr hiff rfl rfl]
  have hc : (X.powersetCard 2 ∩ E).card = 0 ∨ (X.powersetCard 2 ∩ E).card = 1 ∨
      (X.powersetCard 2 ∩ E).card = 2 ∨ (X.powersetCard 2 ∩ E).card = 3 := by omega
  rcases hc with h|h|h|h <;> rw [h] <;> decide

/-- Triples that induce exactly one edge. -/
def oneEdgeTriples (R : Finset (Fin n)) (E : Family n) : Family n :=
  (R.powersetCard 3).filter fun X ↦ (X.powersetCard 2 ∩ E).card = 1

/-- The degree-square identity, valid also when there are fewer than three vertices. -/
theorem oneEdge_identity (hE : E ⊆ R.powersetCard 2) :
    (oneEdgeTriples R E).card + ∑ x ∈ R, (incidence E x)^2 =
      R.card * E.card + 3 * (tri R E).card := by
  have h := sum_congr (s₁ := R.powersetCard 3) rfl
    (fun X hX ↦ triple_identity95 X E (mem_powersetCard.mp hX).2)
  rw [sum_add_distrib, sum_add_distrib] at h
  have hs : (∑ X ∈ R.powersetCard 3,
        if (X.powersetCard 2 ∩ E).card = 1 then 1 else 0) = (oneEdgeTriples R E).card := by
    unfold oneEdgeTriples
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
  have ht : (∑ X ∈ R.powersetCard 3, if X.powersetCard 2 ⊆ E then 3 else 0) =
      3 * (tri R E).card := by
    unfold tri
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [hs, ht] at h
  rw [sum_incidence_sq95 hE, ← Nat.add_assoc, h, Nat.add_right_comm, sum_induced_edges95 hE]

/-- Summing number of one-edge triples through each vertex counts every such triple thrice. -/
theorem sum_oneEdge_incidence (R : Finset (Fin n)) (E : Family n) :
    ∑ x ∈ R, incidence (oneEdgeTriples R E) x = 3 * (oneEdgeTriples R E).card :=
  sum_incidence_uniform (filter_subset _ _)

end RankThree95
