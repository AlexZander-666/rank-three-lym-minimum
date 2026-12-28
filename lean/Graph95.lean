import Domain95

/-! Graph representation of maximal antichains of rank at most three. -/
namespace RankThree95
open Finset
variable {n : ℕ} {F E : Family n} {R X : Finset (Fin n)}

theorem mem_tri_iff :
    X ∈ tri R E ↔ X ⊆ R ∧ X.card = 3 ∧ X.powersetCard 2 ⊆ E := by
  simp only [tri, mem_filter, mem_powersetCard, and_assoc]

theorem mem_fromGraph_iff :
    X ∈ fromGraph R E ↔
      (X ⊆ univ \ R ∧ X.card = 1) ∨
      (X ⊆ R ∧ X.card = 2 ∧ X ∉ E) ∨
      (X ⊆ R ∧ X.card = 3 ∧ X.powersetCard 2 ⊆ E) := by
  simp only [fromGraph, mem_union, mem_powersetCard, mem_sdiff, mem_tri_iff, or_assoc,
    and_assoc]

theorem eligible_empty_singleton : Eligible ({∅} : Family n) := by
  refine ⟨?_, ?_, fun X ↦ ⟨∅, mem_singleton_self _, .inr (empty_subset X)⟩⟩
  · simp
  · simp

theorem graph_zero_obstruction :
    covered (∅ : Finset (Fin 0)) ∅ ∧ ¬ Eligible (fromGraph (∅ : Finset (Fin 0)) ∅) := by
  refine ⟨⟨empty_subset _, by simp⟩, ?_⟩
  intro h
  obtain ⟨Y, hY, _⟩ := h.2.2 ∅
  have h0 : Y.card = 0 := by
    have hle := card_le_univ Y
    simpa using hle
  simp [mem_fromGraph_iff, h0] at hY

/-- Remove the chosen singleton vertices and take the unchosen pairs as edges. -/
theorem Eligible.to_graph (h : Eligible F) :
    F = {∅} ∨ ∃ (R : Finset (Fin n)) (E : Family n),
      (R.card = 0 ∨ 2 ≤ R.card) ∧ covered R E ∧ F = fromGraph R E := by
  obtain ⟨hrank, hanti, hmax⟩ := h
  by_cases h0 : ∅ ∈ F
  · left
    ext X
    rw [mem_singleton]
    exact ⟨fun hx ↦ (hanti ∅ h0 X hx (empty_subset X)).symm, fun he ↦ he.symm ▸ h0⟩
  right
  let R := univ.filter fun x : Fin n ↦ {x} ∉ F
  let E := R.powersetCard 2 \ F
  have hR (x : Fin n) : x ∈ R ↔ {x} ∉ F := by simp [R]
  have hpos (X : Finset (Fin n)) (hx : X ∈ F) : 0 < X.card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr fun he ↦ h0 (he ▸ hx))
  have hsub (X : Finset (Fin n)) (hx : X ∈ F) (hc : 2 ≤ X.card) : X ⊆ R := by
    intro x hxX
    apply (hR x).mpr
    intro hs
    have he := hanti {x} hs X hx (singleton_subset_iff.mpr hxX)
    rw [← he, card_singleton] at hc
    omega
  have hlarge (X : Finset (Fin n)) (hx : X ∈ F) (hs : X ⊆ R) : 2 ≤ X.card := by
    have hp := hpos X hx
    by_contra hlt
    obtain ⟨x, rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
    exact (hR x).mp (singleton_subset_iff.mp hs) hx
  have hext (X : Finset (Fin n)) (hs : X ⊆ R) (hc : X.card ≤ 2) (hn : X ∉ F) :
      ∃ Y ∈ F, X ⊆ Y ∧ X.card < Y.card := by
    obtain ⟨Y, hy, hxy | hyx⟩ := hmax X
    · refine ⟨Y, hy, hxy, ?_⟩
      exact lt_of_not_ge fun hle ↦ hn ((eq_of_subset_of_card_le hxy hle).symm ▸ hy)
    · have hl := hlarge Y hy (hyx.trans hs)
      exact False.elim (hn (eq_of_subset_of_card_le hyx (hc.trans hl) ▸ hy))
  have htri (X : Finset (Fin n)) (hx : X ∈ F) (hc : X.card = 3) : X ∈ tri R E := by
    have hs := hsub X hx (by omega)
    refine mem_tri_iff.mpr ⟨hs, hc, ?_⟩
    intro P hp
    obtain ⟨hpx, hp2⟩ := mem_powersetCard.mp hp
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hpx.trans hs, hp2⟩, ?_⟩
    intro hf
    rw [hanti P hf X hx hpx] at hp2
    omega
  refine ⟨R, E, ?_, ⟨sdiff_subset, ?_⟩, ?_⟩
  · by_cases hr : R.card = 1
    · have hn : R ∉ F := fun hf ↦ by
        have := hlarge R hf (Subset.refl R)
        omega
      obtain ⟨Y, hyF, _, hc⟩ := hext R (Subset.refl R) (by omega) hn
      have hy := hsub Y hyF (by omega)
      have := card_le_card hy
      omega
    · omega
  · intro X hx
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    obtain ⟨Y, hy, hxy, hlt⟩ := hext X hs hc.le hn
    have := hrank Y hy
    exact ⟨Y, htri Y hy (by omega), hxy⟩
  · ext X
    rw [mem_fromGraph_iff]
    constructor
    · intro hx
      have hp := hpos X hx
      have hu := hrank X hx
      by_cases h1 : X.card = 1
      · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
        exact .inl ⟨singleton_subset_iff.mpr (by simp [hR, hx]), h1⟩
      by_cases h2 : X.card = 2
      · exact .inr (.inl ⟨hsub X hx h2.ge, h2, fun he ↦ (mem_sdiff.mp he).2 hx⟩)
      exact .inr (.inr (mem_tri_iff.mp (htri X hx (by omega))))
    · rintro (⟨hs, hc⟩ | ⟨hs, hc, hn⟩ | ⟨hs, hc, he⟩)
      · obtain ⟨x, rfl⟩ := card_eq_one.mp hc
        by_contra hn
        exact (mem_sdiff.mp (singleton_subset_iff.mp hs)).2 ((hR x).mpr hn)
      · by_contra hf
        exact hn (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hs, hc⟩, hf⟩)
      obtain ⟨Y, hy, hxy | hyx⟩ := hmax X
      · have hu := hrank Y hy
        exact (eq_of_subset_of_card_le hxy (by omega)).symm ▸ hy
      have hl := hlarge Y hy (hyx.trans hs)
      by_cases h2 : Y.card = 2
      · exact False.elim ((mem_sdiff.mp (he (mem_powersetCard.mpr ⟨hyx, h2⟩))).2 hy)
      exact eq_of_subset_of_card_le hyx (by omega) ▸ hy

/-- Coverage of edges guarantees maximality against arbitrary subsets of the ground set. -/
theorem covered.eligible (h : covered R E) (hn : 0 < n)
    (hr : R.card = 0 ∨ 2 ≤ R.card) : Eligible (fromGraph R E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hx
    rcases mem_fromGraph_iff.mp hx with ⟨_, hc⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> omega
  · intro X hx Y hy hxy
    have hle := card_le_card hxy
    apply eq_of_subset_of_card_le hxy
    by_contra hlt
    have hdisj (hs : X ⊆ univ \ R) (h1 : X.card = 1) (hyR : Y ⊆ R) : False := by
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
      exact (mem_sdiff.mp (hs hx)).2 (hyR (hxy hx))
    rcases mem_fromGraph_iff.mp hx with ⟨hs, h1⟩ | ⟨_, h2, hne⟩ | ⟨_, h3, _⟩
    · rcases mem_fromGraph_iff.mp hy with ⟨_, h1'⟩ | ⟨hyR, _, _⟩ | ⟨hyR, _, _⟩
      · omega
      · exact hdisj hs h1 hyR
      · exact hdisj hs h1 hyR
    · rcases mem_fromGraph_iff.mp hy with ⟨_, h1'⟩ | ⟨_, h2', _⟩ | ⟨_, _, he⟩
      · omega
      · omega
      · exact hne (he (mem_powersetCard.mpr ⟨hxy, h2⟩))
    · rcases mem_fromGraph_iff.mp hy with ⟨_, hc⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> omega
  · intro X
    have hsing (x : Fin n) (hx : x ∉ R) : {x} ∈ fromGraph R E :=
      mem_fromGraph_iff.mpr (.inl ⟨singleton_subset_iff.mpr
        (mem_sdiff.mpr ⟨mem_univ x, hx⟩), card_singleton x⟩)
    by_cases hs : X ⊆ R
    · rcases hr with h0 | h2
      · have he := card_eq_zero.mp h0
        let x : Fin n := ⟨0, hn⟩
        refine ⟨{x}, hsing x (by simp [he]), .inl ?_⟩
        exact hs.trans (by simp [he])
      by_cases hc : X.card ≤ 2
      · obtain ⟨P, hxp, hpR, hp⟩ := exists_subsuperset_card_eq hs hc h2
        by_cases he : P ∈ E
        · obtain ⟨Y, hy, hpy⟩ := h.2 P he
          exact ⟨Y, mem_fromGraph_iff.mpr (.inr (.inr (mem_tri_iff.mp hy))),
            .inl (hxp.trans hpy)⟩
        · exact ⟨P, mem_fromGraph_iff.mpr (.inr (.inl ⟨hpR, hp, he⟩)), .inl hxp⟩
      obtain ⟨T, htx, ht⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
      by_cases he : T.powersetCard 2 ⊆ E
      · exact ⟨T, mem_fromGraph_iff.mpr (.inr (.inr ⟨htx.trans hs, ht, he⟩)), .inr htx⟩
      obtain ⟨P, hp, hne⟩ := not_subset.mp he
      obtain ⟨hpt, hp2⟩ := mem_powersetCard.mp hp
      have hpx := hpt.trans htx
      exact ⟨P, mem_fromGraph_iff.mpr (.inr (.inl ⟨hpx.trans hs, hp2, hne⟩)), .inr hpx⟩
    · obtain ⟨x, hx, hnR⟩ := not_subset.mp hs
      exact ⟨{x}, hsing x hnR, .inr (singleton_subset_iff.mpr hx)⟩

theorem eligible_iff_graph (hn : 0 < n) (F : Family n) :
    Eligible F ↔ F = {∅} ∨ ∃ (R : Finset (Fin n)) (E : Family n),
      (R.card = 0 ∨ 2 ≤ R.card) ∧ covered R E ∧ F = fromGraph R E := by
  refine ⟨Eligible.to_graph, ?_⟩
  rintro (rfl | ⟨R, E, hr, h, rfl⟩)
  · exact eligible_empty_singleton
  · exact h.eligible hn hr

/-- The empty-set family is the only eligible family on an empty ground set. -/
theorem eligible_zero_iff (F : Family 0) : Eligible F ↔ F = {∅} := by
  refine ⟨fun h ↦ ?_, fun he ↦ he.symm ▸ eligible_empty_singleton⟩
  have hempty (X : Finset (Fin 0)) : X = ∅ := by
    apply card_eq_zero.mp
    simpa using card_le_univ X
  obtain ⟨Y, hy, _⟩ := h.2.2 ∅
  ext X
  rw [hempty X, mem_singleton]
  exact ⟨fun _ ↦ rfl, fun _ ↦ hempty Y ▸ hy⟩

theorem eligible_iff_graph_all (F : Family n) :
    Eligible F ↔ F = {∅} ∨ (0 < n ∧ ∃ (R : Finset (Fin n)) (E : Family n),
      (R.card = 0 ∨ 2 ≤ R.card) ∧ covered R E ∧ F = fromGraph R E) := by
  by_cases hn : 0 < n
  · simp only [hn, true_and, eligible_iff_graph hn]
  · obtain rfl : n = 0 := by omega
    simp [eligible_zero_iff]

end RankThree95
