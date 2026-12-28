import Isolates95
import Charges95
import Delta95

namespace RankThree95
set_option maxHeartbeats 1000000
theorem exactComparison (n a b e T k l m z mLL H W U V : ℤ)
    (hn : 10000 ≤ n) (ha : 48*n ≤ 100*a) (hb : 48*n ≤ 100*b)
    (ht : 99*n ≤ 100*(a+b)) (hs : a+b ≤ n)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hz : U*V ≤ z) (hm : 0 ≤ mLL)
    (hu : 0 ≤ U) (hv : U ≤ V) (hvB : V ≤ b) (hh : 0 ≤ H) (hw : 0 ≤ W)
    (hH : n*H ≤ 10*W) (hW : W = 0 ∨ n ≤ 10*W)
    (hall : W = 0 → m = mLL) (hd : a+b-U-V+W-H ≤ 2*(k+l))
    (hpos : U = 0 → a ≤ 2*k)
    (hc : 1000*((n-2)*(a*b-e)+3*T) ≤ 126*n^2)
    (hcost : 1000*(3*b-(n-2))*k+1000*(3*a-(n-2))*l-210*n*W+
      max (399*n*mLL) (1000*(n-2)*z) ≤ 1000*((n-2)*(a*b-e)+3*T))
    (hmin : eightE n (a+b) e T ≤ -Bval n) :
    U = 0 ∧ 2*k = a+a%2 ∧ l = 0 ∧ m = 0 ∧ winner n (n-a-b) (a-b) (a%2) := by
  let C := (n-2)*(a*b-e)+3*T
  let k₀ := (a+a%2)/2
  have hA : 440*n ≤ 1000*(3*b-(n-2)) := by omega
  have hB : 440*n ≤ 1000*(3*a-(n-2)) := by omega
  have h1 := mul_le_mul_of_nonneg_right hA hk
  have h2 := mul_le_mul_of_nonneg_right hB hl
  have h3 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1000*(n-2) by omega)
  have h4 := le_max_right (399*n*mLL) (1000*(n-2)*z)
  have hz' : 440*n*(k+l)-210*n*W+1000*(n-2)*U*V ≤ 1000*C := by
    unfold C
    linarith only [hcost,h1,h2,h3,h4]
  have h0 := oneSide n (a+b) U V W H (k+l) C hn ht hu (by omega) hw hh hH hd hz' hc
  have hU : U = 0 := by omega
  have hkk := hpos hU
  have hk0 : 2*k₀ = a+a%2 := by unfold k₀; omega
  have hkk' : k₀ ≤ k := by omega
  have h5 := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hkk')
  have h6 := le_max_left (399*n*mLL) (1000*(n-2)*z)
  let F := C - (3*b-(n-2))*k₀
  have hF : 440*n*(k+l-k₀)-210*n*W+399*n*mLL+3000*0 ≤ 1000*F := by
    unfold F C
    linarith only [hcost,h2,h5,h6]
  have hr := rigidity n W H k l k₀ m mLL 0 F hn hh hH hW hkk' hl (by omega) hm
    (by decide) hall hF
  have hf : eightE n (a+b) e T =
      -n^2+6*n+score n (n-a-b) (a-b) (a%2) + 8*F := by
    rw [← eightE_template n a b k₀ _ hk0]
    unfold F C eightE
    ring
  have hs' := classify n (n-a-b) (a-b) (a%2) hn (by omega) (by omega) (by omega)
  rw [neg_Bval_eq_best, hf] at hmin
  obtain ⟨hF0,heq,hL,_,hM,_⟩ := hr.2 (by omega)
  exact ⟨hU, by omega, hL,hM,hs'.2.mp (by omega)⟩
end RankThree95
