import CodexBTresExtremos

/- Codex B · Cuatro identidades polinómicas para toda la franja.
   En [k,k+1] se usan las potencias de x-k y k+1-x.
   Todos los coeficientes mostrados son positivos. -/
namespace CodexBIntervaloDeLosLogaritmos
open CodexBTresExtremos
variable {x : ℝ}
set_option maxHeartbeats 4400000

theorem tramo8 (l : 8≤x) (h : x≤9) : 1500*|P x|≤x^5 := by
  have A : 0≤x-8 := by linarith
  have B : 0≤9-x := by linarith
  have E : x^5+1500*P x =
    32768*(x-8)^0*(9-x)^10 +
    348160*(x-8)^1*(9-x)^9 +
    896000*(x-8)^2*(9-x)^8 +
    2023040*(x-8)^3*(9-x)^7 +
    5005480*(x-8)^4*(9-x)^6 +
    8546417*(x-8)^5*(9-x)^5 +
    8952165*(x-8)^6*(9-x)^4 +
    5840910*(x-8)^7*(9-x)^3 +
    2369250*(x-8)^8*(9-x)^2 +
    557685*(x-8)^9*(9-x)^1 +
    59049*(x-8)^10*(9-x)^0 := by
    unfold P
    ring
  have S : 0≤x^5+1500*P x := by rw [E];positivity
  have H : 0≤x^5 := by positivity
  have G : 0≤x-8 := by linarith
  have K : 0≤(9-x) := by linarith
  have V : 0≤(10-x) := by linarith
  have T : 0≤(-P x) := by
    rw [P,←mul_neg,neg_sub];positivity
  rw [abs_of_nonpos (by linarith only [T] : P x≤0)]
  linarith only [S]

theorem tramo9 (l : 9≤x) (h : x≤10) : 1500*|P x|≤x^5 := by
  have A : 0≤x-9 := by linarith
  have B : 0≤10-x := by linarith
  have E : x^5-1500*P x =
    59049*(x-9)^0*(10-x)^10 +
    623295*(x-9)^1*(10-x)^9 +
    2959740*(x-9)^2*(10-x)^8 +
    8204490*(x-9)^3*(10-x)^7 +
    14555745*(x-9)^4*(10-x)^6 +
    17333299*(x-9)^5*(10-x)^5 +
    14337050*(x-9)^6*(10-x)^4 +
    8383000*(x-9)^7*(10-x)^3 +
    3388000*(x-9)^8*(10-x)^2 +
    854000*(x-9)^9*(10-x)^1 +
    100000*(x-9)^10*(10-x)^0 := by
    unfold P
    ring
  have S : 0≤x^5-1500*P x := by rw [E];positivity
  have H : 0≤x^5 := by positivity
  have G : 0≤x-8 := by linarith
  have K : 0≤(x-9) := by linarith
  have V : 0≤(10-x) := by linarith
  have T : 0≤(P x) := by
    have t : P x=(x-8)^2*(x-9)^3*(12-x)^4*(10-x) := by unfold P;ring
    rw [t];positivity
  rw [abs_of_nonneg T]
  linarith only [S]

theorem tramo10 (l : 10≤x) (h : x≤11) : 1500*|P x|≤x^5 := by
  have A : 0≤x-10 := by linarith
  have B : 0≤11-x := by linarith
  have E : x^5+1500*P x =
    100000*(x-10)^0*(11-x)^10 +
    954000*(x-10)^1*(11-x)^9 +
    3904000*(x-10)^2*(11-x)^8 +
    8913000*(x-10)^3*(11-x)^7 +
    12431050*(x-10)^4*(11-x)^6 +
    11063301*(x-10)^5*(11-x)^5 +
    6633755*(x-10)^6*(11-x)^4 +
    3042510*(x-10)^7*(11-x)^3 +
    1216760*(x-10)^8*(11-x)^2 +
    367305*(x-10)^9*(11-x)^1 +
    53051*(x-10)^10*(11-x)^0 := by
    unfold P
    ring
  have S : 0≤x^5+1500*P x := by rw [E];positivity
  have H : 0≤x^5 := by positivity
  have G : 0≤x-8 := by linarith
  have K : 0≤(x-9) := by linarith
  have V : 0≤(x-10) := by linarith
  have T : 0≤(-P x) := by
    have t : -P x=(x-8)^2*(x-9)^3*(12-x)^4*(x-10) := by unfold P;ring
    rw [t];positivity
  rw [abs_of_nonpos (by linarith only [T] : P x≤0)]
  linarith only [S]

theorem tramo11 (l : 11≤x) (h : x≤12) : 1500*|P x|≤x^5 := by
  have A : 0≤x-11 := by linarith
  have B : 0≤12-x := by linarith
  have E : x^5+1500*P x =
    53051*(x-11)^0*(12-x)^10 +
    693715*(x-11)^1*(12-x)^9 +
    4154450*(x-11)^2*(12-x)^8 +
    14462690*(x-11)^3*(12-x)^7 +
    31738135*(x-11)^4*(12-x)^6 +
    45395783*(x-11)^5*(12-x)^5 +
    42723420*(x-11)^6*(12-x)^4 +
    26264160*(x-11)^7*(12-x)^3 +
    10281600*(x-11)^8*(12-x)^2 +
    2384640*(x-11)^9*(12-x)^1 +
    248832*(x-11)^10*(12-x)^0 := by
    unfold P
    ring
  have S : 0≤x^5+1500*P x := by rw [E];positivity
  have H : 0≤x^5 := by positivity
  have G : 0≤x-8 := by linarith
  have K : 0≤(x-9) := by linarith
  have V : 0≤(x-10) := by linarith
  have T : 0≤(-P x) := by
    have t : -P x=(x-8)^2*(x-9)^3*(12-x)^4*(x-10) := by unfold P;ring
    rw [t];positivity
  rw [abs_of_nonpos (by linarith only [T] : P x≤0)]
  linarith only [S]

theorem pequena (l : 8≤x) (h : x≤12) : |f x| ≤ 1/1500 := by
  have t : 0<x := by linarith
  have e : 1500*|P x|≤x^5 := by
    rcases le_total x 9 with w|w
    · exact tramo8 l w
    rcases le_total x 10 with s|s
    · exact tramo9 w s
    rcases le_total x 11 with b|b
    · exact tramo10 s b
    exact tramo11 b h
  rw [f,abs_div,abs_of_pos (by positivity : 0<x^5),
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm,one_mul]
  exact e

end CodexBIntervaloDeLosLogaritmos
#print axioms CodexBIntervaloDeLosLogaritmos.pequena
