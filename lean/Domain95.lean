import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace RankThree95
abbrev Family (n : ℕ) := Finset (Finset (Fin n))
variable {n : ℕ}

/-- Maximality is tested against every subset, without a rank restriction on X. -/
def Eligible (F : Family n) : Prop :=
  (∀ X ∈ F, X.card ≤ 3) ∧
  (∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y → X = Y) ∧
  (∀ X : Finset (Fin n), ∃ Y ∈ F, X ⊆ Y ∨ Y ⊆ X)

def tri (R : Finset (Fin n)) (E : Family n) : Family n :=
  (R.powersetCard 3).filter fun X ↦ X.powersetCard 2 ⊆ E

def covered (R : Finset (Fin n)) (E : Family n) : Prop :=
  E ⊆ R.powersetCard 2 ∧ (∀ X ∈ E, ∃ Y ∈ tri R E, X ⊆ Y)

def fromGraph (R : Finset (Fin n)) (E : Family n) : Family n :=
  ((Finset.univ \ R).powersetCard 1 ∪ (R.powersetCard 2 \ E)) ∪ tri R E

end RankThree95
