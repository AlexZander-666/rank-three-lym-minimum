import Target95
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! Maximum cuts, their defect identity and the vertex-move inequality for Problem 95. -/

namespace RankThree95
open Finset
variable {n : ℕ} {A B R : Finset (Fin n)} {E : Family n} {x : Fin n}

/-- A bipartition of R maximizing the number of edges meeting both sides. -/
structure IsMaxCut (R : Finset (Fin n)) (E : Family n) (A B : Finset (Fin n)) : Prop where
  disj : Disjoint A B
  union : A ∪ B = R
  max : ∀ C D, Disjoint C D → C ∪ D = R → (cross C D ∩ E).card ≤ (cross A B ∩ E).card

/-- Existence includes the empty vertex set and graphs with isolated vertices. -/
theorem exists_maxCut (R : Finset (Fin n)) (E : Family n) : ∃ A B, IsMaxCut R E A B := by
  classical
  let cuts := (R.powerset ×ˢ R.powerset).filter fun p ↦ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = R
  have hc {C D : Finset (Fin n)} (hd : Disjoint C D) (hu : C ∪ D = R) :
      (C, D) ∈ cuts := by
    exact mem_filter.mpr ⟨mk_mem_product (mem_powerset.mpr (hu ▸ subset_union_left))
      (mem_powerset.mpr (hu ▸ subset_union_right)), hd, hu⟩
  obtain ⟨⟨A, B⟩, hab, hm⟩ := exists_max_image cuts (fun p ↦ (cross p.1 p.2 ∩ E).card)
    ⟨(R, ∅), hc (by simp) (by simp)⟩
  exact ⟨A, B, (mem_filter.mp hab).2.1, (mem_filter.mp hab).2.2,
    fun C D h h' ↦ hm (C, D) (hc h h')⟩

/-- The orientation of a cut does not affect its edges. -/
theorem cross_swap (A B : Finset (Fin n)) : cross A B = cross B A := by
  ext Y
  simp only [cross, mem_sdiff, union_comm B A]
  tauto

/-- The maximum-cut condition is symmetric. -/
theorem IsMaxCut.symm (h : IsMaxCut R E A B) : IsMaxCut R E B A := by
  refine ⟨h.disj.symm, (union_comm B A).trans h.union, ?_⟩
  rw [cross_swap B A]
  exact h.max

/-- In a disjoint cut every crossing pair has one endpoint on each side. -/
theorem mem_cross_iff (hd : Disjoint A B) {Y : Finset (Fin n)} :
    Y ∈ cross A B ↔ ∃ a ∈ A, ∃ b ∈ B, Y = {a, b} := by
  have hd' := disjoint_left.mp hd
  simp only [cross, mem_sdiff, mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨hs, hc⟩, hA⟩, hB⟩
    obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp hc
    have ha := mem_union.mp (hs (show a ∈ ({a,b} : Finset _) by simp))
    have hb := mem_union.mp (hs (show b ∈ ({a,b} : Finset _) by simp))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hA ⟨by simp [insert_subset_iff, singleton_subset_iff, ha, hb], hc⟩).elim
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ⟨b, hb, a, ha, pair_comm _ _⟩
    · exact (hB ⟨by simp [insert_subset_iff, singleton_subset_iff, ha, hb], hc⟩).elim
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hab : a ≠ b := fun e ↦ hd' ha (e.symm ▸ hb)
    exact ⟨⟨⟨by simp [insert_subset_iff, singleton_subset_iff, ha, hb], card_eq_two.mpr ⟨a, b, hab, rfl⟩⟩,
      fun h ↦ hd' (h.1 (by simp)) hb⟩, fun h ↦ hd' ha (h.1 (by simp))⟩

theorem cross_unique (hd : Disjoint A B) {a b c d : Fin n}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hD : d ∈ B)
    (he : ({a,b} : Finset (Fin n)) = {c,d}) : a = c ∧ b = d := by
  have ha' : a ∈ ({c,d} : Finset _) := he ▸ (by simp : a ∈ ({a,b} : Finset _))
  have hb' : b ∈ ({c,d} : Finset _) := he ▸ (by simp : b ∈ ({a,b} : Finset _))
  simp only [mem_insert, mem_singleton] at ha' hb'
  exact ⟨ha'.resolve_right (fun e ↦ disjoint_left.mp hd ha (e.symm ▸ hD)),
    hb'.resolve_left (fun e ↦ disjoint_left.mp hd hc (e ▸ hb))⟩

/-- Number of all potential crossing pairs. -/
theorem card_cross (hd : Disjoint A B) : (cross A B).card = A.card * B.card := by
  rw [← card_product, eq_comm]
  refine card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    exact (mem_cross_iff hd).mpr ⟨_, (mem_product.mp hp).1, _, (mem_product.mp hp).2, rfl⟩
  · intro p hp q hq he
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hc, hD⟩ := mem_product.mp hq
    exact Prod.ext (cross_unique hd ha hb hc hD he).1 (cross_unique hd ha hb hc hD he).2
  · intro Y hY
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_cross_iff hd).mp hY
    exact ⟨(a,b), mk_mem_product ha hb, rfl⟩

/-- The complete cross graph gives a vertex every possible opposite neighbor. -/
theorem incidence_cross (hd : Disjoint A B) (hx : x ∈ A) : incidence (cross A B) x = B.card := by
  unfold incidence
  symm
  refine card_bij (fun b _ ↦ {x, b}) ?_ ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨(mem_cross_iff hd).mpr ⟨x, hx, b, hb, rfl⟩, by simp⟩
  · intro b hb d hd' he
    exact (cross_unique hd hx hb hx hd' he).2
  · intro Y hY
    obtain ⟨hY, hxY⟩ := mem_filter.mp hY
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_cross_iff hd).mp hY
    simp only [mem_insert, mem_singleton] at hxY
    have hxa := hxY.resolve_right (fun e ↦ disjoint_left.mp hd hx (e.symm ▸ hb))
    exact ⟨b, hb, by rw [hxa]⟩

/-- Present plus missing crossing incidences give the size of the opposite side. -/
theorem incidence_split (hd : Disjoint A B) (hx : x ∈ A) (E : Family n) :
    incidence (cross A B ∩ E) x + incidence (cross A B \ E) x = B.card := by
  rw [← incidence_cross hd hx]
  unfold incidence
  have he : ((cross A B \ E).filter fun Y ↦ x ∈ Y) =
      ((cross A B).filter fun Y ↦ x ∈ Y) \ E := by
    ext
    simp only [mem_sdiff, mem_filter]
    tauto
  rw [he, ← filter_inter, card_inter_add_card_sdiff]

/-- A vertex cannot gain crossing edges by changing sides. -/
theorem IsMaxCut.move (h : IsMaxCut R E A B) (hx : x ∈ A) :
    incidence (A.powersetCard 2 ∩ E) x ≤ incidence (cross A B ∩ E) x := by
  have hd : Disjoint (A.erase x) (insert x B) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨hne, ha⟩ := mem_erase.mp hy
    exact disjoint_left.mp h.disj ha ((mem_insert.mp hy').resolve_left hne)
  have hu : A.erase x ∪ insert x B = R := by
    rw [← h.union]
    ext y
    by_cases he : y = x
    · simp [he, hx]
    · simp [he]
  let kept := (cross A B ∩ E).filter fun Y ↦ x ∉ Y
  let gain := (A.powersetCard 2 ∩ E).filter fun Y ↦ x ∈ Y
  have dk : Disjoint gain kept := disjoint_left.mpr fun _ hg hk ↦
    (mem_filter.mp hk).2 (mem_filter.mp hg).2
  have sub : gain ∪ kept ⊆ cross (A.erase x) (insert x B) ∩ E := by
    intro Y hy
    rcases mem_union.mp hy with hg | hk
    · obtain ⟨h1, hxY⟩ := mem_filter.mp hg
      obtain ⟨h2, hE⟩ := mem_inter.mp h1
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp h2
      refine mem_inter.mpr ⟨(mem_cross_iff hd).mpr ?_, hE⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
      simp only [mem_insert, mem_singleton] at hxY
      rcases hxY with rfl | rfl
      · exact ⟨b, mem_erase.mpr ⟨hab.symm, hs (by simp)⟩, x, mem_insert_self _ _, pair_comm _ _⟩
      · exact ⟨a, mem_erase.mpr ⟨hab, hs (by simp)⟩, x, mem_insert_self _ _, rfl⟩
    · obtain ⟨h1, hxY⟩ := mem_filter.mp hk
      obtain ⟨h2, hE⟩ := mem_inter.mp h1
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_cross_iff h.disj).mp h2
      have hne : a ≠ x := fun e ↦ hxY (mem_insert.mpr (Or.inl e.symm))
      exact mem_inter.mpr ⟨(mem_cross_iff hd).mpr
        ⟨a, mem_erase.mpr ⟨hne, ha⟩, b, mem_insert_of_mem hb, rfl⟩, hE⟩
  have key := (card_le_card sub).trans (h.max _ _ hd hu)
  rw [card_union_of_disjoint dk] at key
  have parts : incidence (cross A B ∩ E) x + kept.card = (cross A B ∩ E).card :=
    card_filter_add_card_filter_not (fun Y ↦ x ∈ Y)
  exact Nat.le_of_add_le_add_right (key.trans_eq parts.symm)

/-- Inequality (8) on the first side. The second follows by applying it to h.symm. -/
theorem IsMaxCut.cap (h : IsMaxCut R E A B) (hx : x ∈ A) :
    incidence (A.powersetCard 2 ∩ E) x + incidence (cross A B \ E) x ≤ B.card :=
  (Nat.add_le_add_right (h.move hx) _).trans_eq (incidence_split h.disj hx E)

/-- The defect in (7), multiplied by four to avoid rounding for odd cardinalities. -/
theorem cut_identity (hd : Disjoint A B) (hu : A ∪ B = R) (E : Family n) :
    4 * ((cross A B \ E).card : ℤ) + ((A.card : ℤ) - B.card)^2 =
      (R.card : ℤ)^2 - 4 * ((cross A B ∩ E).card : ℤ) := by
  have h1 := card_sdiff_add_card_inter (cross A B) E
  rw [card_cross hd] at h1
  have h2 : R.card = A.card + B.card := hu ▸ card_union_of_disjoint hd
  have h3 := congrArg Int.ofNat h1
  rw [h2, Int.natCast_add]
  change (↑((cross A B \ E).card + (cross A B ∩ E).card) : ℤ) = ↑(A.card * B.card) at h3
  rw [Int.natCast_add, Int.natCast_mul] at h3
  grind

/-- Inequality (8) on the second side, retaining the original order of the cut. -/
theorem IsMaxCut.cap_right (h : IsMaxCut R E A B) (hx : x ∈ B) :
    incidence (B.powersetCard 2 ∩ E) x + incidence (cross A B \ E) x ≤ A.card := by
  rw [cross_swap A B]
  exact h.symm.cap hx

/-- Transfer a lower bound from any witness cut to the maximum cut's defect. -/
theorem IsMaxCut.defect_le (h : IsMaxCut R E A B) {C D : Finset (Fin n)}
    (hd : Disjoint C D) (hu : C ∪ D = R) {k : ℤ}
    (hw : (R.card : ℤ)^2 - 4 * ((cross C D ∩ E).card : ℤ) ≤ k) :
    4 * ((cross A B \ E).card : ℤ) + ((A.card : ℤ) - B.card)^2 ≤ k := by
  rw [cut_identity h.disj h.union]
  have hm := h.max C D hd hu
  omega

theorem imbalance (n r : ℤ) (hn : 10000 ≤ n) (hr : r^2 ≤ 8*n) : 100*r ≤ 3*n := by
  by_contra h
  have hs := Int.mul_pos (show 0 < 100*r-3*n by omega) (show 0 < 100*r+3*n by omega)
  have he : (100*r-3*n)*(100*r+3*n) = 10000*r^2-9*n^2 := by grind
  have hn' := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  rw [show n*n = n^2 by grind] at hn'
  omega

/-- The two side-size bounds of (7), deduced from its defect bound. -/
theorem cut_balance (hd : Disjoint A B) (hu : A ∪ B = R) (hn : 10000 ≤ n)
    (ht : 99*n ≤ 100*R.card)
    (hr : ((A.card : ℤ) - B.card)^2 ≤ 8*(n : ℤ)) :
    (48*n ≤ 100*A.card ∧ 100*A.card ≤ 52*n) ∧
      (48*n ≤ 100*B.card ∧ 100*B.card ≤ 52*n) := by
  have hR : R.card ≤ n := (card_le_univ R).trans_eq (Fintype.card_fin _)
  have hsum : R.card = A.card + B.card := hu ▸ card_union_of_disjoint hd
  have hn' : 10000 ≤ (n : ℤ) := by omega
  have ha := imbalance _ _ hn' hr
  have hb := imbalance (n : ℤ) ((B.card : ℤ)-A.card) hn' (by
    have he : ((B.card : ℤ)-A.card)^2 = ((A.card : ℤ)-B.card)^2 := by grind
    exact he.trans_le hr)
  omega

end RankThree95
