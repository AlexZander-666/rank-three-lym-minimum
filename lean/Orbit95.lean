import Template95
import Mathlib.Logic.Equiv.Fintype

/-! Isomorphism of the graphs inside a part and the orbits of the listed families. -/
namespace RankThree95
open Finset
variable {n : ℕ} {A B C H P Q S : Finset (Fin n)} {D E F G : Family n}

theorem inside.isolated_pair (hi : inside A D) (h0 : A.card ≠ 0) (h3 : A.card ≠ 3) :
    ∃ P ∈ D, ∀ x ∈ P, incidence D x = 1 := by
  have hc := hi.card_twice
  have hm := hi.2.2
  by_cases he : (A.filter fun x ↦ incidence D x = 2).Nonempty
  · obtain ⟨c, hc'⟩ := he
    have hpos := card_pos.mpr (show (A.filter fun x ↦ incidence D x = 2).Nonempty
      from ⟨c, hc'⟩)
    have hd := (mem_filter.mp hc').2
    have hn : ¬D ⊆ D.filter (fun Y ↦ c ∈ Y) := by
      intro hs
      have ht := card_le_card hs
      change D.card ≤ incidence D c at ht
      have ht' : incidence D c ≤ D.card := card_le_card (filter_subset _ _)
      omega
    obtain ⟨P, hp, hnp⟩ := not_subset.mp hn
    refine ⟨P, hp, ?_⟩
    intro x hx
    have ha := (mem_powersetCard.mp (hi.1 hp)).1 hx
    refine (hi.2.1 x ha).resolve_right ?_
    intro h2
    have heq := card_le_one.mp (hm.trans_le (by omega)) x (mem_filter.mpr ⟨ha, h2⟩) c hc'
    exact hnp (mem_filter.mpr ⟨hp, heq ▸ hx⟩)
  · obtain ⟨P, hp⟩ := card_pos.mp (show 0 < D.card by omega)
    refine ⟨P, hp, ?_⟩
    intro x hx
    have ha := (mem_powersetCard.mp (hi.1 hp)).1 hx
    exact (hi.2.1 x ha).resolve_right fun h2 ↦ he ⟨x, mem_filter.mpr ⟨ha, h2⟩⟩

theorem inside.remove_isolated (hi : inside A D) (hp : P ∈ D)
    (hiso : ∀ x ∈ P, incidence D x = 1) : inside (A \ P) (D.erase P) := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hi.1 hp)
  have hdeg (x : Fin n) (hx : x ∉ P) : incidence (D.erase P) x = incidence D x := by
    unfold incidence
    congr 1
    ext Y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨fun e ↦ hx (e ▸ h.2), h.1⟩, h.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Y hy
    obtain ⟨hne, hyD⟩ := mem_erase.mp hy
    obtain ⟨hya, hyc⟩ := mem_powersetCard.mp (hi.1 hyD)
    refine mem_powersetCard.mpr ⟨?_, hyc⟩
    intro x hx
    refine mem_sdiff.mpr ⟨hya hx, ?_⟩
    intro hxp
    have hle : (D.filter fun U ↦ x ∈ U).card ≤ 1 := (hiso x hxp).le
    exact hne (card_le_one.mp hle Y (mem_filter.mpr ⟨hyD, hx⟩) P (mem_filter.mpr ⟨hp, hxp⟩))
  · intro x hx
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
    rw [hdeg x hn]
    exact hi.2.1 x ha
  · have he : ((A \ P).filter fun x ↦ incidence (D.erase P) x = 2) =
        (A.filter fun x ↦ incidence D x = 2) := by
      ext x
      by_cases hx : x ∈ P
      · simp [hx, hiso x hx]
      · simp [hx, hdeg x hx]
    rw [he, hi.2.2, card_sdiff_of_subset hs]
    have := card_le_card hs
    omega

theorem inside.three_repr (hi : inside A D) (ha : A.card = 3) :
    ∃ c ∈ A, D = (A.powersetCard 2).erase (A.erase c) := by
  have hc := hi.2.2
  obtain ⟨c, hm⟩ := card_pos.mp (hc.symm ▸ (show 0 < A.card % 2 by omega) :
    0 < (A.filter fun x ↦ incidence D x = 2).card)
  obtain ⟨hca, hd⟩ := mem_filter.mp hm
  have hsize := hi.card_twice
  have he : D.filter (fun Y ↦ c ∈ Y) = D :=
    eq_of_subset_of_card_le (filter_subset _ _) (show D.card ≤ incidence D c by omega)
  refine ⟨c, hca, eq_of_subset_of_card_le ?_ ?_⟩
  · intro Y hy
    have hcy := (mem_filter.mp (show Y ∈ D.filter (fun Y ↦ c ∈ Y) by rwa [he])).2
    exact mem_erase.mpr ⟨fun e ↦ notMem_erase c A (e ▸ hcy), hi.1 hy⟩
  · have hp : A.erase c ∈ A.powersetCard 2 :=
      mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hca, ha]⟩
    rw [card_erase_of_mem hp, card_powersetCard, ha]
    have : Nat.choose 3 2 = 3 := by decide
    omega

theorem map_agrees {α β : Type} {f g : α ↪ β} {U : Finset α}
    (h : ∀ x ∈ U, f x = g x) : U.map f = U.map g := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact mem_map.mpr ⟨x, hx, (h x hx).symm⟩

theorem extend_outside (e : Equiv.Perm (Fin n)) (hs : Disjoint S P)
    (ht : Disjoint (S.map e.toEmbedding) Q) (hc : P.card = Q.card) :
    ∃ f : Equiv.Perm (Fin n), (∀ x ∈ S, f x = e x) ∧ P.map f.toEmbedding = Q := by
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_map_finset_eq P Q hc
  let u : ↥(S ∪ P : Finset (Fin n)) → Fin n := fun x ↦ if x.val ∈ S then e x else g x
  have hint (x y : Fin n) (hx : x ∈ S) (hy : y ∈ P) : e x ≠ g y := by
    intro he
    exact disjoint_left.mp ht (mem_map.mpr ⟨x, hx, rfl⟩)
      (by rw [← hg]; exact mem_map.mpr ⟨y, hy, he.symm⟩)
  have hu : Function.Injective u := by
    intro x y hxy
    apply Subtype.ext
    dsimp [u] at hxy
    split at hxy <;> split at hxy
    · exact e.injective hxy
    · rename_i hx hy
      exact (hint x y hx ((mem_union.mp y.property).resolve_left hy) hxy).elim
    · rename_i hx hy
      exact (hint y x hy ((mem_union.mp x.property).resolve_left hx) hxy.symm).elim
    · exact g.injective hxy
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair Subtype.val u Subtype.val_injective hu
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    simpa [u, hx] using hf ⟨x, mem_union_left _ hx⟩
  · rw [← hg]
    apply map_agrees
    intro x hx
    have hn := disjoint_left.mp hs.symm hx
    simpa [u, hn] using hf ⟨x, mem_union_right _ hx⟩

abbrev liftPerm (e : Equiv.Perm (Fin n)) := (mapEmbedding e.toEmbedding).toEmbedding

theorem inside.map_agrees_on (hi : inside A D) {e f : Equiv.Perm (Fin n)}
    (h : ∀ x ∈ A, f x = e x) :
    D.map (liftPerm f) = D.map (liftPerm e) := by
  apply map_agrees
  intro Y hy
  exact map_agrees (fun x hx ↦ h x ((mem_powersetCard.mp (hi.1 hy)).1 hx))

theorem inside.iso (hi : inside A D) (hj : inside C E) (hc : A.card = C.card) :
    ∃ e : Equiv.Perm (Fin n), A.map e.toEmbedding = C ∧ D.map (liftPerm e) = E := by
  induction A using Finset.strongInductionOn generalizing C D E with
  | _ A ih =>
    by_cases h0 : A.card = 0
    · have hs := hi.card_twice
      have ht := hj.card_twice
      have hC := card_eq_zero.mp (show C.card = 0 by omega)
      have hD := card_eq_zero.mp (show D.card = 0 by omega)
      have hE := card_eq_zero.mp (show E.card = 0 by omega)
      exact ⟨Equiv.refl _, by simp [card_eq_zero.mp h0, hC], by simp [hD, hE]⟩
    by_cases h3 : A.card = 3
    · obtain ⟨a, ha, hD⟩ := hi.three_repr h3
      obtain ⟨c, hc', hE⟩ := hj.three_repr (hc.symm.trans h3)
      obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq ({a} : Finset _) {c} (by simp)
      obtain ⟨f, hfa, hf⟩ := extend_outside e (S := {a}) (P := A.erase a) (Q := C.erase c)
        (by simp) (by rw [he]; simp) (by rw [card_erase_of_mem ha, card_erase_of_mem hc', hc])
      have hfc : ({a} : Finset (Fin n)).map f.toEmbedding = {c} :=
        (map_agrees (f := f.toEmbedding) (g := e.toEmbedding) hfa).trans he
      have hfac : f.toEmbedding a = c := by simpa using hfc
      have hA : A.map f.toEmbedding = C := by
        calc
          _ = (insert a (A.erase a)).map f.toEmbedding := by rw [insert_erase ha]
          _ = C := by rw [map_insert, hf, hfac, insert_erase hc']
      refine ⟨f, hA, ?_⟩
      rw [hD, hE, map_erase]
      change (map (mapEmbedding f.toEmbedding).toEmbedding (A.powersetCard 2)).erase
        ((A.erase a).map f.toEmbedding) = _
      rw [← powersetCard_map, hA, hf]
    obtain ⟨P, hp, hiso⟩ := hi.isolated_pair h0 h3
    obtain ⟨Q, hq, hjso⟩ := hj.isolated_pair (by omega) (by omega)
    obtain ⟨hpA, hpc⟩ := mem_powersetCard.mp (hi.1 hp)
    obtain ⟨hqC, hqc⟩ := mem_powersetCard.mp (hj.1 hq)
    have hi' := hi.remove_isolated hp hiso
    have hj' := hj.remove_isolated hq hjso
    have hlt := sdiff_ssubset hpA (card_pos.mp (show 0 < P.card by omega))
    obtain ⟨e, he, he'⟩ := ih (A \ P) hlt hi' hj' (by
      rw [card_sdiff_of_subset hpA, card_sdiff_of_subset hqC, hpc, hqc, hc])
    obtain ⟨f, hfe, hf⟩ := extend_outside e (S := A \ P) (P := P) (Q := Q)
      (disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp h).2)
      (by rw [he]; exact disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp h).2) (hpc.trans hqc.symm)
    have hf' := (map_agrees (f := f.toEmbedding) (g := e.toEmbedding) hfe).trans he
    have hDf := (hi'.map_agrees_on hfe).trans he'
    refine ⟨f, ?_, ?_⟩
    · calc
        _ = (A \ P ∪ P).map f.toEmbedding := by rw [sdiff_union_of_subset hpA]
        _ = C := by rw [map_union, hf', hf, sdiff_union_of_subset hqC]
    · calc
        _ = (insert P (D.erase P)).map (liftPerm f) := by rw [insert_erase hp]
        _ = E := by
          rw [map_insert, hDf]
          change insert (P.map f.toEmbedding) (E.erase Q) = E
          rw [hf, insert_erase hq]

theorem map_cross_perm (e : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    (cross A B).map (liftPerm e) = cross (A.map e.toEmbedding) (B.map e.toEmbedding) := by
  unfold cross liftPerm
  rw [map_sdiff, map_sdiff, ← powersetCard_map, ← powersetCard_map, ← powersetCard_map,
    map_union]

theorem relabel_fromGraph (e : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (D : Family n) :
    Relabel (fromGraph A D) (fromGraph (A.map e.toEmbedding) (D.map (liftPerm e))) := by
  have hu : (univ : Finset (Fin n)).map e.toEmbedding = univ := by
    ext x
    simp only [mem_map_equiv, mem_univ]
  have hs : univ \ A.map e.toEmbedding = (univ \ A).map e.toEmbedding := by
    rw [map_sdiff, hu]
  refine ⟨e, fun X ↦ ?_⟩
  have hm : X.map e.toEmbedding ∈ D.map (liftPerm e) ↔ X ∈ D :=
    mem_map' (liftPerm e)
  rw [mem_fromGraph_iff, mem_fromGraph_iff, hs, powersetCard_map]
  simp only [hm, map_subset_map, card_map, liftPerm]

theorem row.relabel_same {s r p : ℤ} (hf : row F s r p) (hg : row G s r p) : Relabel F G := by
  obtain ⟨A, B, D, hd, hs, hr, _, hi, rfl⟩ := hf
  obtain ⟨C, H, E, hd', hs', hr', _, hj, rfl⟩ := hg
  obtain ⟨e, he, he'⟩ := hi.iso hj (by omega)
  obtain ⟨f, hfe, hfb⟩ := extend_outside e (Q := H) hd (by rwa [he]) (by omega)
  have hfa := (map_agrees (f := f.toEmbedding) (g := e.toEmbedding) hfe).trans he
  have hfd := (hi.map_agrees_on hfe).trans he'
  have h := relabel_fromGraph f (A ∪ B) (cross A B ∪ D)
  rw [map_union, map_union, map_cross_perm, hfa, hfb, hfd] at h
  exact h

theorem mem_singleton_fromGraph (x : Fin n) :
    {x} ∈ fromGraph A D ↔ x ∉ A := by
  simp [mem_fromGraph_iff]

theorem row.singleton_invariant {s r p u v w : ℤ} (hf : row F s r p) (hg : row G u v w)
    (h : Relabel F G) : s = u := by
  obtain ⟨A, B, D, hd, hs, _, _, _, rfl⟩ := hf
  obtain ⟨C, H, E, hd', hs', _, _, _, rfl⟩ := hg
  obtain ⟨e, he⟩ := h
  have hmap : (A ∪ B).map e.toEmbedding = C ∪ H := by
    ext x
    have hm := he {e.symm x}
    rw [map_singleton, Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
      mem_singleton_fromGraph, mem_singleton_fromGraph] at hm
    rw [mem_map_equiv]
    exact not_iff_not.mp hm
  have hc := congrArg Finset.card hmap
  rw [card_map, card_union_of_disjoint hd, card_union_of_disjoint hd'] at hc
  omega

theorem winner_relabel_iff (s r p u v w : ℤ) (hw : winner n s r p) (hw' : winner n u v w)
    (F G : Family n) (hf : row F s r p) (hg : row G u v w) :
    Relabel F G ↔ (s = u ∧ r = v ∧ p = w) := by
  constructor
  · intro h
    have hs := hf.singleton_invariant hg h
    unfold winner at hw hw'
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact hf.relabel_same hg

end RankThree95
