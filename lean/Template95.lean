import Graph95
import Target95
import Cut95
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Counts and triangle coverage for the representative graph of a row. -/
namespace RankThree95
open Finset
variable {n : ℕ} {A B P T : Finset (Fin n)} {D : Family n} {x y z b : Fin n}

theorem inside.card_twice (hi : inside A D) :
    2 * D.card = A.card + A.card % 2 := by
  have hsum : (∑ x ∈ A, incidence D x) = 2 * D.card := by
    calc
      _ = ∑ x ∈ A, ∑ Y ∈ D, if x ∈ Y then 1 else (0 : ℕ) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_filter]
        simp [incidence]
      _ = ∑ Y ∈ D, ∑ x ∈ A, if x ∈ Y then 1 else (0 : ℕ) := sum_comm
      _ = ∑ _Y ∈ D, (2 : ℕ) := by
        refine sum_congr rfl fun Y hY ↦ ?_
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hi.1 hY)
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
        simp [hc]
      _ = _ := by simp [Nat.mul_comm]
  rw [← hsum, ← hi.2.2]
  calc
    _ = ∑ x ∈ A, (1 + if incidence D x = 2 then 1 else (0 : ℕ)) := by
      refine sum_congr rfl fun x hx ↦ ?_
      rcases hi.2.1 x hx with h | h <;> simp [h]
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

theorem inside.card_cross_union (hi : inside A D) (hd : Disjoint A B) :
    (cross A B ∪ D).card = A.card * B.card + D.card := by
  have hdis : Disjoint (cross A B) D := by
    exact disjoint_left.mpr fun _ h h' ↦
      (mem_sdiff.mp (mem_sdiff.mp h).1).2 (hi.1 h')
  rw [card_union_of_disjoint hdis, card_cross hd]

theorem inside.insert_mem_tri (hi : inside A D) (hd : Disjoint A B)
    (hb : b ∈ B) (hp : P ∈ D) :
    insert b P ∈ tri (A ∪ B) (cross A B ∪ D) := by
  obtain ⟨hpa, hc⟩ := mem_powersetCard.mp (hi.1 hp)
  have hba : b ∉ A := disjoint_left.mp hd.symm hb
  have hbp : b ∉ P := fun h ↦ hba (hpa h)
  have hs : insert b P ⊆ A ∪ B :=
    insert_subset_iff.mpr ⟨mem_union_right _ hb, hpa.trans subset_union_left⟩
  refine mem_tri_iff.mpr ⟨hs, by rw [card_insert_of_notMem hbp, hc], ?_⟩
  intro Q hq
  obtain ⟨hqs, hqc⟩ := mem_powersetCard.mp hq
  by_cases hqa : Q ⊆ A
  · have hqp : Q ⊆ P := by
      intro x hx
      exact (mem_insert.mp (hqs hx)).resolve_left (fun e ↦ hba (e ▸ hqa hx))
    have he := eq_of_subset_of_card_le hqp (by omega)
    exact mem_union_right _ (he.symm ▸ hp)
  have hn : ¬Q ⊆ B := by
    intro hqb
    have hsb : Q ⊆ {b} := by
      intro x hx
      apply mem_singleton.mpr
      exact (mem_insert.mp (hqs hx)).resolve_right
        (fun h ↦ disjoint_left.mp hd (hpa h) (hqb hx))
    have := card_le_card hsb
    rw [card_singleton] at this
    omega
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨hqs.trans hs, hqc⟩, fun h ↦ hqa (mem_powersetCard.mp h).1⟩,
    fun h ↦ hn (mem_powersetCard.mp h).1⟩)

theorem inside.covered (hi : inside A D) (hd : Disjoint A B) (hb : B.Nonempty) :
    covered (A ∪ B) (cross A B ∪ D) := by
  constructor
  · intro Y hy
    rcases mem_union.mp hy with h | h
    · exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hi.1 h)
    exact mem_powersetCard.mpr ⟨hs.trans subset_union_left, hc⟩
  · intro Y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨a, ha, b, hb', rfl⟩ := (mem_cross_iff hd).mp h
      have hpos : 0 < incidence D a := by
        rcases hi.2.1 a ha with h' | h' <;> omega
      obtain ⟨P, hp⟩ := card_pos.mp hpos
      obtain ⟨hpD, hap⟩ := mem_filter.mp hp
      refine ⟨_, hi.insert_mem_tri hd hb' hpD, ?_⟩
      exact insert_subset_iff.mpr ⟨mem_insert_of_mem hap,
        singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    obtain ⟨b, hb'⟩ := hb
    exact ⟨_, hi.insert_mem_tri hd hb' h, subset_insert _ _⟩

theorem inside.two_incident (hi : inside A D) (hx : x ∈ A)
    (hxy : ({x, y} : Finset (Fin n)) ∈ D) (hxz : ({x, z} : Finset (Fin n)) ∈ D)
    (hyx : y ≠ x) (hyz : y ≠ z) : incidence D x = 2 := by
  have hne : ({x, y} : Finset (Fin n)) ≠ {x, z} := by
    intro he
    have hm : y ∈ ({x, z} : Finset (Fin n)) := he ▸ (by simp : y ∈ ({x, y} : Finset (Fin n)))
    simp [hyx, hyz] at hm
  have h2 : 1 < incidence D x :=
    one_lt_card.mpr ⟨_, mem_filter.mpr ⟨hxy, by simp⟩,
      _, mem_filter.mpr ⟨hxz, by simp⟩, hne⟩
  rcases hi.2.1 x hx with h | h <;> omega

theorem inside.no_triangle (hi : inside A D) (ht : T ⊆ A) (hc : T.card = 3) :
    ¬T.powersetCard 2 ⊆ D := by
  intro he
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hc
  have hx : x ∈ A := ht (by simp)
  have hy : y ∈ A := ht (by simp)
  have hxy' : ({x, y} : Finset (Fin n)) ∈ D :=
    he (mem_powersetCard.mpr ⟨by simp [insert_subset_iff], card_pair hxy⟩)
  have hxz' : ({x, z} : Finset (Fin n)) ∈ D :=
    he (mem_powersetCard.mpr ⟨by simp [insert_subset_iff], card_pair hxz⟩)
  have hyz' : ({y, z} : Finset (Fin n)) ∈ D :=
    he (mem_powersetCard.mpr ⟨by simp, card_pair hyz⟩)
  have degx := hi.two_incident hx hxy' hxz' hxy.symm hyz
  rw [pair_comm] at hxy'
  have degy := hi.two_incident hy hxy' hyz' hxy hxz
  have h2 : 1 < (A.filter fun v ↦ incidence D v = 2).card :=
    one_lt_card.mpr ⟨_, mem_filter.mpr ⟨hx, degx⟩, _, mem_filter.mpr ⟨hy, degy⟩, hxy⟩
  rw [hi.2.2] at h2
  omega

theorem inside.triangle_decomp (hi : inside A D) (hd : Disjoint A B)
    (ht : T ∈ tri (A ∪ B) (cross A B ∪ D)) :
    ∃ b ∈ B, ∃ P ∈ D, insert b P = T := by
  obtain ⟨hs, hc, he⟩ := mem_tri_iff.mp ht
  have hin (Q : Finset (Fin n)) (hqt : Q ∈ T.powersetCard 2) (hqa : Q ⊆ A) : Q ∈ D := by
    refine (mem_union.mp (he hqt)).resolve_left ?_
    intro hq
    exact (mem_sdiff.mp (mem_sdiff.mp hq).1).2
      (mem_powersetCard.mpr ⟨hqa, (mem_powersetCard.mp hqt).2⟩)
  have hna : ¬T ⊆ A := by
    intro ha
    exact hi.no_triangle ha hc fun Q hq ↦ hin Q hq ((mem_powersetCard.mp hq).1.trans ha)
  obtain ⟨b, hbt, hba⟩ := not_subset.mp hna
  have hb := (mem_union.mp (hs hbt)).resolve_left hba
  have hpa : T.erase b ⊆ A := by
    intro y hy
    obtain ⟨hyb, hyt⟩ := mem_erase.mp hy
    refine (mem_union.mp (hs hyt)).resolve_right ?_
    intro hyB
    have hp : ({y, b} : Finset (Fin n)) ∈ T.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hyt, singleton_subset_iff.mpr hbt⟩,
        card_pair hyb⟩
    rcases mem_union.mp (he hp) with hq | hq
    · exact (mem_sdiff.mp hq).2 (mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hyB, singleton_subset_iff.mpr hb⟩, card_pair hyb⟩)
    · exact disjoint_left.mp hd ((mem_powersetCard.mp (hi.1 hq)).1 (by simp)) hb
  have hp : T.erase b ∈ T.powersetCard 2 := mem_powersetCard.mpr
    ⟨erase_subset _ _, by rw [card_erase_of_mem hbt, hc]⟩
  exact ⟨b, hb, T.erase b, hin _ hp hpa, insert_erase hbt⟩

theorem inside.card_tri (hi : inside A D) (hd : Disjoint A B) :
    (tri (A ∪ B) (cross A B ∪ D)).card = B.card * D.card := by
  rw [← card_product, eq_comm]
  refine card_bij (fun q _ ↦ insert q.1 q.2) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hb, hp⟩ := mem_product.mp hq
    exact hi.insert_mem_tri hd hb hp
  · rintro ⟨b, P⟩ h ⟨c, Q⟩ h' he
    obtain ⟨hb, hp⟩ := mem_product.mp h
    obtain ⟨hc, hq⟩ := mem_product.mp h'
    change insert b P = insert c Q at he
    have hpa : P ⊆ A := (mem_powersetCard.mp (hi.1 hp)).1
    have hqa : Q ⊆ A := (mem_powersetCard.mp (hi.1 hq)).1
    have hm : b ∈ insert c Q := he ▸ mem_insert_self b P
    obtain rfl := (mem_insert.mp hm).resolve_right (fun hq ↦ disjoint_left.mp hd (hqa hq) hb)
    have hbp : b ∉ P := fun hp ↦ disjoint_left.mp hd (hpa hp) hb
    have hbq : b ∉ Q := fun hq ↦ disjoint_left.mp hd (hqa hq) hb
    have he' := congrArg (fun S : Finset (Fin n) ↦ S.erase b) he
    simp only [erase_insert hbp, erase_insert hbq] at he'
    rw [he']
  · intro Y hY
    obtain ⟨b, hb, P, hp, he⟩ := hi.triangle_decomp hd hY
    exact ⟨(b, P), mk_mem_product hb hp, he⟩

/-- The range of the theorem forces both parts of each representative to be nonempty. -/
theorem winner_side_bounds (hn : 10000 ≤ n) {s r p : ℤ} (hw : winner n s r p)
    (hs : (n : ℤ) - A.card - B.card = s) (hr : (A.card : ℤ) - B.card = r) :
    2 ≤ A.card ∧ 1 ≤ B.card := by
  unfold winner at hw
  omega

theorem row.eligible {F : Family n} {s r p : ℤ} (hf : row F s r p) (hn : 10000 ≤ n)
    (hw : winner n s r p) : Eligible F := by
  obtain ⟨A, B, D, hd, hs, hr, _, hi, rfl⟩ := hf
  obtain ⟨ha, hb⟩ := winner_side_bounds hn hw hs hr
  have hcov := hi.covered hd (card_pos.mp hb)
  exact hcov.eligible (by omega) (.inr (ha.trans (card_le_card subset_union_left)))

end RankThree95
