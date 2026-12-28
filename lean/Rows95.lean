import Target95

/-! Existence of the matching or path graph and every listed family. -/
namespace RankThree95
open Finset
variable {n : ℕ} {A P : Finset (Fin n)} {D : Family n}

theorem inside.adjoin_pair (h : inside (A \ P) D) (hp : P ⊆ A) (hc : P.card = 2) :
    inside A (insert P D) := by
  have hold (x : Fin n) (hx : x ∉ P) : incidence (insert P D) x = incidence D x := by
    simp [incidence, filter_insert, hx]
  have hnew (x : Fin n) (hx : x ∈ P) : incidence (insert P D) x = 1 := by
    have h0 : (D.filter fun Y ↦ x ∈ Y) = ∅ := by
      apply filter_false_of_mem
      intro Y hy hxy
      exact (mem_sdiff.mp ((mem_powersetCard.mp (h.1 hy)).1 hxy)).2 hx
    simp [incidence, filter_insert, hx, h0]
  refine ⟨?_, ?_, ?_⟩
  · intro Y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_powersetCard.mpr ⟨hp, hc⟩
    obtain ⟨hs, hyc⟩ := mem_powersetCard.mp (h.1 hy)
    exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset, hyc⟩
  · intro x hx
    by_cases hxp : x ∈ P
    · exact .inl (hnew x hxp)
    rw [hold x hxp]
    exact h.2.1 x (mem_sdiff.mpr ⟨hx, hxp⟩)
  · have he : (A.filter fun x ↦ incidence (insert P D) x = 2) =
        ((A \ P).filter fun x ↦ incidence D x = 2) := by
      ext x
      by_cases hx : x ∈ P
      · simp [hnew x hx, hx]
      · simp [hold x hx, hx]
    rw [he, h.2.2, card_sdiff_of_subset hp, hc]
    have := card_le_card hp
    omega

theorem inside_path {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    inside {x, y, z} {{x, y}, {x, z}} := by
  have hne : ({x, y} : Finset (Fin n)) ≠ {x, z} := by
    intro he
    have : y ∈ ({x, z} : Finset (Fin n)) := he ▸ (by simp : y ∈ ({x, y} : Finset (Fin n)))
    simp [hxy.symm, hyz] at this
  have hx : incidence {{x, y}, {x, z}} x = 2 := by
    simp [incidence, filter_insert, filter_singleton, hne]
  have hy : incidence {{x, y}, {x, z}} y = 1 := by
    simp [incidence, filter_insert, filter_singleton, hxy.symm, hyz]
  have hz : incidence {{x, y}, {x, z}} z = 1 := by
    simp [incidence, filter_insert, filter_singleton, hxz.symm, hyz.symm]
  refine ⟨?_, ?_, ?_⟩
  · intro Y hY
    simp only [mem_insert, mem_singleton] at hY
    rcases hY with rfl | rfl
    · simp [mem_powersetCard, insert_subset_iff, hxy]
    · simp [mem_powersetCard, insert_subset_iff, hxz]
  · simp [hx, hy, hz]
  · simp [filter_insert, hx, hy, hz, hxy, hxz, hyz]

/-- Repeatedly split off a pair, ending with either no vertices or one three-vertex path. -/
theorem exists_inside (A : Finset (Fin n)) (ha : A.card ≠ 1) : ∃ D, inside A D := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h0 : A.card = 0
    · rw [card_eq_zero.mp h0]
      exact ⟨∅, by simp [inside]⟩
    by_cases h3 : A.card = 3
    · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
      exact ⟨_, inside_path hxy hxz hyz⟩
    obtain ⟨P, hp, hc⟩ := exists_subset_card_eq (show 2 ≤ A.card by omega)
    have hlt := sdiff_ssubset hp (card_pos.mp (show 0 < P.card by omega))
    have hrem : (A \ P).card ≠ 1 := by
      rw [card_sdiff_of_subset hp, hc]
      omega
    obtain ⟨D, hd⟩ := ih (A \ P) hlt hrem
    exact ⟨_, hd.adjoin_pair hp hc⟩

theorem exists_row_of_sizes {a b : ℕ} {s r p : ℤ}
    (hsize : a + b ≤ n) (ha : 2 ≤ a) (hs : (n : ℤ) - a - b = s)
    (hr : (a : ℤ) - b = r) (hp : (a : ℤ) % 2 = p) :
    ∃ F : Family n, row F s r p := by
  have ht : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨A, haU, hA⟩ := exists_subset_card_eq
    (show a ≤ (univ : Finset (Fin n)).card by omega)
  obtain ⟨B, hbU, hB⟩ := exists_subset_card_eq
    (show b ≤ (univ \ A).card by rw [card_sdiff_of_subset haU]; omega)
  have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (hbU hy)).2 hx
  obtain ⟨D, hD⟩ := exists_inside A (by omega)
  refine ⟨_, A, B, D, hd, ?_, ?_, ?_, hD, rfl⟩
  · rwa [hA, hB]
  · rwa [hA, hB]
  · rwa [hA]

/-- All six entries in the table have a labelled representative. -/
theorem winner_exists_row (hn : 10000 ≤ n) (s r p : ℤ) (hw : winner n s r p) :
    ∃ F : Family n, row F s r p := by
  let a := (((n : ℤ) - s + r) / 2).toNat
  let b := (((n : ℤ) - s - r) / 2).toNat
  apply exists_row_of_sizes (a := a) (b := b)
  all_goals
    dsimp [a, b]
    unfold winner at hw
    omega

end RankThree95
