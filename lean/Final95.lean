import Orbit95
import Template95
import Rows95
import Structure95

/-! Reduction of the full theorem to classification of competing covered graphs. -/
namespace RankThree95

def Competition95 : Prop :=
  ∀ {n : ℕ}, 10000 ≤ n → ∀ (R : Finset (Fin n)) (E : Family n),
    covered R E → weight (fromGraph R E) ≤ minimum95 n →
    ∃ s r p : ℤ, winner n s r p ∧ row (fromGraph R E) s r p

theorem exact_of_competition (hc : Competition95) : Exact95 := by
  intro n hn
  have characterize (F : Family n) (hf : Eligible F) (hw : weight F ≤ minimum95 n) :
      ∃ s r p : ℤ, winner n s r p ∧ row F s r p := by
    rcases hf.to_graph with rfl | ⟨R, E, _, hcov, rfl⟩
    · have hlt : minimum95 n < 1 :=
        lt_trans (minimum95_lt_half hn) (div_lt_self zero_lt_one one_lt_two)
      have he : weight ({∅} : Family n) = 1 := by simp [weight]
      exact False.elim (hlt.not_ge (he ▸ hw))
    · exact hc hn R E hcov hw
  refine ⟨?_, ?_, winner_exists_row hn, winner_relabel_iff (n := n)⟩
  · intro F hf
    rcases le_total (minimum95 n) (weight F) with h | h
    · exact h
    obtain ⟨s, r, p, hw, hr⟩ := characterize F hf h
    exact (hr.attains hn hw).ge
  · intro F
    constructor
    · rintro ⟨hf, he⟩
      exact characterize F hf he.le
    · rintro ⟨s, r, p, hw, hr⟩
      exact ⟨hr.eligible hn hw, hr.attains hn hw⟩

end RankThree95
