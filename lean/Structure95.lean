import Balance95
import Template95
import Energy95
import Rows95
namespace RankThree95
open Finset
variable {n : ℕ} {A B R : Finset (Fin n)} {E D : Family n}

def internalD (A B : Finset (Fin n)) (E : Family n) (x : Fin n) :=
  incidence (A.powersetCard 2 ∩ E) x + incidence (B.powersetCard 2 ∩ E) x

theorem internal_swap (A B : Finset (Fin n)) (E : Family n) :
    internalD B A E = internalD A B E := by
  funext x
  exact Nat.add_comm _ _

theorem internal_left (hd : Disjoint A B) {x : Fin n} (hx : x ∈ A) :
    internalD A B E x = incidence (A.powersetCard 2 ∩ E) x := by
  have hz : incidence (B.powersetCard 2 ∩ E) x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro Y h
    obtain ⟨hY,hxY⟩ := mem_filter.mp h
    exact disjoint_left.mp hd hx ((mem_powersetCard.mp (mem_inter.mp hY).1).1 hxY)
  unfold internalD
  rw [hz, Nat.add_zero]

theorem internal_sum (h : IsMaxCut R E A B) :
    ∑ x ∈ R, internalD A B E x =
       2*((A.powersetCard 2 ∩ E).card + (B.powersetCard 2 ∩ E).card) := by
  rw [← h.union, sum_union h.disj]
  have h1 : ∑ x ∈ A, internalD A B E x = 2*(A.powersetCard 2 ∩ E).card := by
    rw [← uniform_incidence_sum (inter_subset_left (s₁ := A.powersetCard 2) (s₂ := E))]
    exact sum_congr rfl fun _ hx ↦ internal_left h.disj hx
  have h2 : ∑ x ∈ B, internalD A B E x = 2*(B.powersetCard 2 ∩ E).card := by
    rw [← internal_swap, ← uniform_incidence_sum (inter_subset_left (s₁ := B.powersetCard 2) (s₂ := E))]
    exact sum_congr rfl fun _ hx ↦ internal_left h.disj.symm hx
  omega

theorem internal_cap (h : IsMaxCut R E A B) (ha : 100*A.card ≤ 52*n)
    (hb : 100*B.card ≤ 52*n) (x : Fin n) (hx : x ∈ R) :
    1000*(incidence (cross A B \ E) x + internalD A B E x) ≤ 520*n := by
  rw [← h.union] at hx
  rcases mem_union.mp hx with hx | hx
  · rw [internal_left h.disj hx]
    have := h.cap hx
    omega
  · rw [← internal_swap, internal_left h.disj.symm hx]
    have := h.cap_right hx
    omega

theorem positive_inside (hD : D ⊆ A.powersetCard 2)
    (hpos : ∀ x ∈ A, 0 < incidence D x)
    (he : 2*D.card = A.card+A.card%2) : inside A D := by
  have hs := uniform_incidence_sum hD
  have hu (x : Fin n) (hx : x ∈ A) : incidence D x ≤ 2 := by
    have h1 : ∑ _y ∈ A.erase x, (1:ℕ) ≤ ∑ y ∈ A.erase x, incidence D y :=
      sum_le_sum fun y hy ↦ hpos y (mem_of_mem_erase hy)
    simp [card_erase_of_mem hx] at h1
    have h2 := add_sum_erase A (incidence D) hx
    omega
  refine ⟨hD, fun x hx ↦ ?_, ?_⟩
  · have := hpos x hx
    have := hu x hx
    omega
  · have hc : (∑ x ∈ A, incidence D x) =
        ∑ x ∈ A, (1 + if incidence D x = 2 then 1 else (0:ℕ)) := by
      refine sum_congr rfl fun x hx ↦ ?_
      have hp := hpos x hx
      have hl := hu x hx
      split <;> omega
    rw [sum_add_distrib, ← sum_filter] at hc
    simp at hc
    omega

theorem row.attains {F : Family n} {s r p : ℤ} (hf : row F s r p) (hn : 10000 ≤ n)
    (hw : winner n s r p) : weight F = minimum95 n := by
  obtain ⟨A, B, D, hd, hs, hr, hp, hi, rfl⟩ := hf
  obtain ⟨_, hb⟩ := winner_side_bounds hn hw hs hr
  have ht := card_union_of_disjoint hd
  have he := hi.card_cross_union hd
  have hT := hi.card_tri hd
  have hk := hi.card_twice
  have H := weight_template (a := A.card) (b := B.card) (k := D.card) (p := p) hn
    (hi.covered hd (card_pos.mp hb)).1 (by omega) (by exact_mod_cast he)
    (by exact_mod_cast hT) (by omega) hp.symm
  exact H.2.mpr (by rw [hs, hr]; exact hw)
end RankThree95
