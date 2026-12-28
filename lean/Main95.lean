import Compare95
import Coarse95
import Mass95
import Final95

namespace RankThree95
open Finset
set_option maxHeartbeats 1500000
variable {n : ℕ} {A B R : Finset (Fin n)} {E : Family n}

theorem oriented (hn : 10000 ≤ n) (h : IsMaxCut R E A B) (hc : covered R E)
    (hw : weight (fromGraph R E) ≤ minimum95 n)
    (hor : (zeros A (internalD A B E)).card ≤ (zeros B (internalD A B E)).card) :
    ∃ s r p : ℤ, winner n s r p ∧ row (fromGraph R E) s r p := by
  let u := internalD A B E
  let M := cross A B \ E
  let k := (A.powersetCard 2 ∩ E).card
  let l := (B.powersetCard 2 ∩ E).card
  let H := chargeHigh R u
  let W := ∑ x ∈ H, u x
  let U := (zeros A u).card
  let V := (zeros B u).card
  let P := ∑ x ∈ R, (incidence M x : ℤ) * u x
  have hE := hc.1
  obtain ⟨hs,ht,hq⟩ := competitor_q hn hE hw
  obtain ⟨_,⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := h.balance_of_Q hE hn hs ht hq
  have hr : R.card = A.card+B.card := h.union ▸ card_union_of_disjoint h.disj
  have hrn : R.card ≤ n := by simpa using R.card_le_univ
  have hsum : ∑ x ∈ R, u x = 2*(k+l) := internal_sum h
  have hK : k+l ≤ 10*n := coarse_internal h hE hn hw
  obtain ⟨hH,hW⟩ := high_data hn u R (by rw [hsum]; omega)
  have hm : M ⊆ R.powersetCard 2 := by
    intro X hx
    rw [← h.union]
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).1
  have hd : R.card + W ≤ 2*(k+l)+U+V+H.card := by
    rw [← hsum]
    exact degree_surplus h hn u
  have hmass : n*H.card ≤ 10*W := chargeHigh_mass R u
  have hcharge := charge_bound hn h.disj h.union (show M ⊆ cross A B from sdiff_subset) u
    (internal_cap h ha' hb') hH
  have hz : U*V ≤ (zeroPairs M u).card := zero_count h hc u rfl
  have ht' : (B.card:ℤ)*k+(A.card:ℤ)*l+0 ≤ ((tri R E).card:ℤ)+P := by
    rw [add_zero]
    unfold P u internalD
    simp only [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_sum]
    exact_mod_cast cut_triangles_le h.disj h.union E
  have he' : (E.card:ℤ)+M.card = (A.card:ℤ)*B.card+k+l := by
    exact_mod_cast cut_edge_count h.disj h.union hE
  have hlow := cost95_lower n _ _ _ _ _ _ _ _ _ he' ht'
  have hmin := (weight_le_minimum_iff (by omega) hE).mp hw
  rw [hr,Nat.cast_add] at hmin
  have hzero (h0 : (U:ℤ) = 0) : (A.card:ℤ) ≤ 2*k := by
    have hpos : ∑ _x ∈ A, (1:ℕ) ≤ ∑ x ∈ A, incidence (A.powersetCard 2 ∩ E) x := by
      apply sum_le_sum
      intro x hx
      rw [← internal_left h.disj hx]
      by_contra! ha0
      have hm0 : x ∈ zeros A u := mem_filter.mpr ⟨hx, show internalD A B E x = 0 by omega⟩
      have hpu : 0 < U := card_pos.mpr ⟨x,hm0⟩
      omega
    rw [uniform_incidence_sum (inter_subset_left (s₁ := A.powersetCard 2) (s₂ := E))] at hpos
    simp at hpos
    exact_mod_cast hpos
  have hV : V ≤ B.card := card_le_card (filter_subset _ _)
  have hcomp := exactComparison n A.card B.card E.card (tri R E).card k l M.card
    (zeroPairs M u).card (lowPairs M u).card H.card W U V
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hz) (by omega) (by omega) (by exact_mod_cast hor) (by omega)
    (by omega) (by omega) (by exact_mod_cast hmass) (by exact_mod_cast hW)
    (fun w ↦ by exact_mod_cast low_all hn u hm (by exact_mod_cast w))
    (by omega) hzero (cost95_le h hE hn hw) (by
      unfold cost95 at hlow
      change -210*(n:ℤ)*W + _ ≤ ((n:ℤ)-2)*1000*M.card - 3000*P at hcharge
      linarith only [hlow,hcharge]) hmin
  obtain ⟨hU,hk,hl,hM,win⟩ := hcomp
  have hi := force_inside h (by exact_mod_cast hU) (by exact_mod_cast hk)
  have hf := recovered_graph h hE (by exact_mod_cast hM) (by exact_mod_cast hl)
  refine ⟨_,_,_,win,A,B,_,h.disj,rfl,rfl,rfl,hi,?_⟩
  rw [h.union, ← hf]

theorem competition : Competition95 := by
  intro n hn R E hc hw
  obtain ⟨A,B,h⟩ := exists_maxCut R E
  rcases le_total (zeros A (internalD A B E)).card (zeros B (internalD A B E)).card with h1|h2
  · exact oriented hn h hc hw h1
  · exact oriented hn h.symm hc hw (by rw [internal_swap A B]; exact h2)

/-- Exact minimum and all orbits for the original Boolean lattice. -/
theorem exact95 : Exact95 := exact_of_competition competition
end RankThree95
