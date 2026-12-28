import Cut95
import Pivot95
import Margin95
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Missing-edge contributions and the two simultaneous lower bounds from (11)–(12). -/

namespace RankThree95
open Finset
variable {n : ℕ} {A B R : Finset (Fin n)} {M : Family n}

/-- High vertices for a given internal degree function. -/
def chargeHigh (R : Finset (Fin n)) (u : Fin n → ℕ) : Finset (Fin n) :=
  R.filter fun x ↦ n ≤ 10 * u x

/-- Missing edges with both endpoints low. -/
def lowPairs (M : Family n) (u : Fin n → ℕ) : Family n :=
  M.filter fun Y ↦ ∀ x ∈ Y, 10 * u x < n

/-- Missing edges with both internal degrees zero. -/
def zeroPairs (M : Family n) (u : Fin n → ℕ) : Family n :=
  M.filter fun Y ↦ ∀ x ∈ Y, u x = 0

def highPairs (M : Family n) (u : Fin n → ℕ) : Family n :=
  M.filter fun Y ↦ ∀ x ∈ Y, n ≤ 10 * u x

def fee (u : Fin n → ℕ) (x : Fin n) : ℤ :=
  max (3000 * (u x : ℤ) - 699 * n) 0

/-- Double counting with arbitrary integral vertex weights. -/
theorem weighted_incidence_sum (hM : ∀ Y ∈ M, Y ⊆ R) (f : Fin n → ℤ) :
    (∑ Y ∈ M, ∑ x ∈ Y, f x) = ∑ x ∈ R, (incidence M x : ℤ) * f x := by
  have aux (x : Fin n) : (incidence M x : ℤ) * f x =
      ∑ Y ∈ M, if x ∈ Y then f x else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [aux]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun Y hY ↦ ?_
  rw [← sum_filter]
  have he : R.filter (fun x ↦ x ∈ Y) = Y := by
    ext x
    exact mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hM Y hY h, h⟩⟩
  rw [he]

/-- Sum the defining degree threshold over all high vertices. -/
theorem chargeHigh_mass (R : Finset (Fin n)) (u : Fin n → ℕ) :
    n * (chargeHigh R u).card ≤ 10 * ∑ x ∈ chargeHigh R u, u x := by
  have h : (∑ _ ∈ chargeHigh R u, n) ≤ ∑ x ∈ chargeHigh R u, 10 * u x :=
    sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, Nat.mul_comm] at h
  exact h

theorem fee_sum (u : Fin n → ℕ)
    (cap : ∀ x ∈ R, 1000 * (incidence M x + u x) ≤ 520 * n) :
    ∑ x ∈ R, (incidence M x : ℤ) * fee u x ≤
      190 * ((n : ℤ) * (∑ x ∈ chargeHigh R u, (u x : ℤ))) := by
  rw [mul_sum, mul_sum]
  unfold chargeHigh
  rw [sum_filter]
  apply sum_le_sum
  intro x hx
  split
  · rw [mul_comm]
    have hh := cap x hx
    exact charge n (u x) (incidence M x) (by omega) (by omega) (by omega)
  · unfold fee
    rw [Int.max_eq_right (by omega), mul_zero]

theorem highPairs_card (hd : Disjoint A B) (hu : A ∪ B = R) (hM : M ⊆ cross A B)
    (u : Fin n → ℕ) :
    4 * ((highPairs M u).card : ℤ) ≤ ((chargeHigh R u).card : ℤ) ^ 2 := by
  have hd' : Disjoint (chargeHigh A u) (chargeHigh B u) :=
    (hd.mono_left (filter_subset _ _)).mono_right (filter_subset _ _)
  have hs : highPairs M u ⊆ cross (chargeHigh A u) (chargeHigh B u) := by
    intro Y hY
    obtain ⟨h, hh⟩ := mem_filter.mp hY
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_cross_iff hd).mp (hM h)
    exact (mem_cross_iff hd').mpr ⟨a, mem_filter.mpr ⟨ha, hh a (by simp)⟩,
      b, mem_filter.mpr ⟨hb, hh b (by simp)⟩, rfl⟩
  have he : chargeHigh R u = chargeHigh A u ∪ chargeHigh B u := by
    rw [← hu]
    exact filter_union _ _ _
  have hc := card_le_card hs
  rw [card_cross hd'] at hc
  have hc' : ((highPairs M u).card : ℤ) ≤
      (chargeHigh A u).card * ((chargeHigh B u).card : ℤ) := by exact_mod_cast hc
  rw [he, card_union_of_disjoint hd', Int.natCast_add]
  have hang := Int.sq_nonneg (((chargeHigh A u).card : ℤ) - (chargeHigh B u).card)
  nlinarith

theorem highPairs_fee (hn : 10000 ≤ n) (hd : Disjoint A B) (hu : A ∪ B = R)
    (hM : M ⊆ cross A B) (u : Fin n → ℕ) (hH : (chargeHigh R u).card ≤ 200) :
    400 * (n : ℤ) * (highPairs M u).card ≤
      20 * ((n : ℤ) * (∑ x ∈ chargeHigh R u, (u x : ℤ))) := by
  have hm := chargeHigh_mass R u
  have hh := doubleHigh n (chargeHigh R u).card (∑ x ∈ chargeHigh R u, (u x : ℤ))
    (by omega) (by omega) (by omega) (by exact_mod_cast hm)
  have hc := highPairs_card hd hu hM u
  rw [pow_two] at hc
  have hk : 20 * ((highPairs M u).card : ℤ) ≤ ∑ x ∈ chargeHigh R u, (u x : ℤ) := by omega
  have hh' := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ (n : ℤ) by omega)
  linarith

def paid (u : Fin n → ℕ) (Y : Finset (Fin n)) : ℤ :=
  ((n : ℤ)-2) * 1000 - 3000 * (∑ x ∈ Y, (u x : ℤ)) +
    (∑ x ∈ Y, fee u x) + (if ∀ x ∈ Y, n ≤ 10*u x then 400 * (n : ℤ) else 0)

theorem paid_lower (hn : 10000 ≤ n) (u : Fin n → ℕ)
    {Y : Finset (Fin n)} (hY : Y.card = 2) :
    max (if ∀ x ∈ Y, 10 * u x < n then 399 * (n : ℤ) else 0)
        (if ∀ x ∈ Y, u x = 0 then 1000 * ((n : ℤ)-2) else 0) ≤ paid u Y := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hY
  have h1 : 3000 * (u a : ℤ) - 699*n ≤ fee u a := le_max_left _ _
  have h2 : 3000 * (u b : ℤ) - 699*n ≤ fee u b := le_max_left _ _
  have h3 : 0 ≤ fee u a := le_max_right _ _
  have h4 : 0 ≤ fee u b := le_max_right _ _
  simp [paid, hab]
  split_ifs <;> omega

theorem paid_pos (hn : 10000 ≤ n) (u : Fin n → ℕ) (hm : ∀ Y ∈ M, Y.card = 2) :
    max (399 * (n : ℤ) * (lowPairs M u).card)
        (1000 * ((n : ℤ)-2) * (zeroPairs M u).card) ≤ ∑ Y ∈ M, paid u Y := by
  apply max_le
  · have h : (∑ Y ∈ M, if ∀ x ∈ Y, 10 * u x < n then 399 * (n : ℤ) else 0)
        ≤ ∑ Y ∈ M, paid u Y :=
      sum_le_sum fun Y hY ↦ (le_max_left _ _).trans (paid_lower hn u (hm Y hY))
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at h
    exact h
  · have h : (∑ Y ∈ M, if ∀ x ∈ Y, u x = 0 then 1000 * ((n : ℤ)-2) else 0)
        ≤ ∑ Y ∈ M, paid u Y :=
      sum_le_sum fun Y hY ↦ (le_max_right _ _).trans (paid_lower hn u (hm Y hY))
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at h
    exact h

theorem paid_sum (hM : ∀ Y ∈ M, Y ⊆ R) (u : Fin n → ℕ) :
    ∑ Y ∈ M, paid u Y =
      ((n : ℤ)-2)*1000*M.card - 3000 * (∑ x ∈ R, (incidence M x : ℤ) * u x) +
      (∑ x ∈ R, (incidence M x : ℤ) * fee u x) + 400*(n : ℤ)*(highPairs M u).card := by
  unfold paid
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    weighted_incidence_sum hM (fun x ↦ (u x : ℤ)), weighted_incidence_sum hM (fee u),
    ← sum_filter, sum_const, nsmul_eq_mul]
  unfold highPairs
  ring

/-- Total missing-edge weight, retaining either all low pairs or all zero pairs. -/
theorem charge_bound (hn : 10000 ≤ n) (hd : Disjoint A B) (hu : A ∪ B = R)
    (hM : M ⊆ cross A B) (u : Fin n → ℕ)
    (cap : ∀ x ∈ R, 1000 * (incidence M x + u x) ≤ 520 * n)
    (hH : (chargeHigh R u).card ≤ 200) :
    -210 * (n : ℤ) * (↑(∑ x ∈ chargeHigh R u, u x) : ℤ) +
      max (399 * (n : ℤ) * (lowPairs M u).card)
        (1000 * ((n : ℤ)-2) * (zeroPairs M u).card) ≤
    ((n : ℤ)-2)*1000*M.card - 3000 * (∑ x ∈ R, (incidence M x : ℤ) * u x) := by
  have hm : ∀ Y ∈ M, Y ⊆ R ∧ Y.card = 2 := by
    intro Y hY
    rw [← hu]
    exact mem_powersetCard.mp (mem_sdiff.mp (mem_sdiff.mp (hM hY)).1).1
  have hp := paid_pos hn u (M := M) fun Y hY ↦ (hm Y hY).2
  rw [paid_sum (R := R) (fun Y hY ↦ (hm Y hY).1)] at hp
  have hf := fee_sum u cap
  have hh := highPairs_fee hn hd hu hM u hH
  rw [Nat.cast_sum]
  linarith only [hp, hf, hh]

end RankThree95
