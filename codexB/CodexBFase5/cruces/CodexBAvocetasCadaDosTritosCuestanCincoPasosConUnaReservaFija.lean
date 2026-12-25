import CodexBAvocetasCincoTritosGobiernanElPasoInverso

/- Codex B · R2116 · Avocetas. Sumar el potencial de los restos
da una cota para cualquier longitud. Se fija además cuánta racha
impar basta al terminar el tramo sin tritos libres. -/
namespace CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasCincoTritosGobiernanElPasoInverso (valor tope movimiento)

def cola (P : ℕ) := (8*P+56)/5

theorem camino {z : ℕ} (u : z%3≠0) (P : ℕ) :
    ∃k y, y%3≠0 ∧ iterar k y=z ∧ peso k y=P ∧ 2*k+valor y≤5*P+valor z := by
  induction P generalizing z with
  | zero => exact ⟨0,z,u,rfl,rfl,by omega⟩
  | succ P ih =>
    obtain ⟨a,_,c,v,g,w,h⟩ := movimiento u
    obtain ⟨k,y,r,l,b,p⟩ := ih v
    exact ⟨k+a,y,r,by rw [sumar,l,g],by rw [Cota.sumaPeso,l,b,w],by omega⟩

theorem inversa {z : ℕ} (u : z%3≠0) (P : ℕ) :
    ∃k≤(5*P+10)/2,∃y,iterar k y=z ∧ peso k y=P := by
  obtain ⟨k,y,_,g,w,h⟩ := camino u P
  have := tope z
  exact ⟨k,by omega,y,g,w⟩

theorem inclina (P k m : ℕ) (a : 2*k≤5*P+10) (b : 8*P+52≤5*m) :
    2^(m+k)*2 < 3^(m+P) := by
  let e := 5*m-(8*P+52)
  have v : 5*m=8*P+52+e := by unfold e; omega
  by_contra! g
  have f := Nat.pow_le_pow_left g 10
  rw [←pow_succ,←pow_mul,←pow_mul] at f
  have r : 2^((m+k+1)*10)≤2^(41*P+164+2*e) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h : 2^(41*P+164+2*e)<3^((m+P)*10) := by
    rw [show (m+P)*10=26*P+104+2*e by omega,pow_add,pow_add (3:ℕ) (_+104),
      pow_add (2:ℕ) (41*P),pow_add (3:ℕ) (26*P)]
    have q : 2^(41*P)≤3^(26*P) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have y : 2^(41*P)*2^164<3^(26*P)*3^104 :=
      (Nat.mul_le_mul_right _ q).trans_lt
        (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))
    exact (Nat.mul_lt_mul_of_pos_right y (by positivity : 0<2^(2*e))).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  exact h.not_ge (f.trans r)

theorem valido {P k : ℕ} (a : k≤(5*P+10)/2) :
    2^(cola P+k)*2 < 3^(cola P+P) :=
  inclina P k (cola P) (by omega) (by unfold cola;omega)

end CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija
#print axioms CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija.camino
#print axioms CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija.inversa
#print axioms CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija.inclina
#print axioms CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija.valido
