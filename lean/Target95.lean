import Domain95
import Arithmetic95
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Choose.Basic

namespace RankThree95
variable {n : ℕ}

def weight (F : Family n) : ℚ :=
  ∑ X ∈ F, (n.choose X.card : ℚ)⁻¹

def Bval (n : ℤ) : ℤ :=
  if n % 4 = 0 then (n-2)*(n-4) else if n % 4 = 1 then (n-1)*(n-5)
  else if n % 4 = 2 then (n-2)*(n-6) else n^2-8*n+3

def minimum95 (n : ℕ) : ℚ :=
  1/2 - (Bval n : ℚ) / (4 * n * ((n : ℚ)-1) * ((n : ℚ)-2))

def incidence (D : Family n) (x : Fin n) : ℕ := (D.filter fun Y ↦ x ∈ Y).card

/-- A graph on A whose components are pairs and, for odd size, a single P₃. -/
def inside (A : Finset (Fin n)) (D : Family n) : Prop :=
  D ⊆ A.powersetCard 2 ∧
  (∀ x ∈ A, incidence D x = 1 ∨ incidence D x = 2) ∧
  (A.filter fun x ↦ incidence D x = 2).card = A.card % 2

def cross (A B : Finset (Fin n)) : Family n :=
  ((A ∪ B).powersetCard 2 \ A.powersetCard 2) \ B.powersetCard 2

def row (F : Family n) (s r p : ℤ) : Prop :=
  ∃ (A B : Finset (Fin n)) (D : Family n),
    Disjoint A B ∧ (n : ℤ) - A.card - B.card = s ∧
    (A.card : ℤ) - B.card = r ∧ (A.card : ℤ) % 2 = p ∧
    inside A D ∧ F = fromGraph (A ∪ B) (cross A B ∪ D)

def Relabel (F G : Family n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ X, X ∈ F ↔ Finset.map e.toEmbedding X ∈ G

/-- Specification only. No assumption about the graph is imposed on the lower bound. -/
def Exact95 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    (∀ F : Family n, Eligible F → minimum95 n ≤ weight F) ∧
    (∀ F : Family n, (Eligible F ∧ weight F = minimum95 n) ↔
      ∃ s r p : ℤ, winner n s r p ∧ row F s r p) ∧
    (∀ s r p : ℤ, winner n s r p → ∃ F : Family n, row F s r p) ∧
    (∀ s r p u v w : ℤ, winner n s r p → winner n u v w →
      ∀ F G : Family n, row F s r p → row G u v w →
      (Relabel F G ↔ (s = u ∧ r = v ∧ p = w)))
end RankThree95
