import CodexBColaInversa
import CodexBPosicion

/- Codex B · Se llevan 7·1597n impares por el procedimiento corto,
   se corrige el peso restante y se reserva al principio del camino
   una fila de Garner. Su tamaño se elige antes que n. -/
namespace CodexBRelojMitad
open Salidas Reinicios CodexBTrazo CodexBColaInversa CodexBFilasEnteras
variable {x y k M n w L : ℕ}

def Bueno (n w : ℕ) := 11184*n≤w ∧ w≤11216*n
def Reloj (M L n w y : ℕ) := ∀ d≥22399*n, ∃ t>0, Filas M L t d w y

theorem cuatro (v : y%3≠0) :
    ∃ x d, x%3≠0 ∧ d≤4 ∧ Trazo d 1 x y := by
  have b : ∃ d, 1≤d ∧ d≤4 ∧ ((2^d*y)%9=4 ∨ (2^d*y)%9=7) := by
    by_cases p : y%9=2 ∨ y%9=8
    · exact ⟨1,by decide,by decide,by omega⟩
    by_cases q : y%9=1 ∨ y%9=4
    · exact ⟨2,by decide,by decide,by omega⟩
    by_cases r : y%9=5
    · exact ⟨3,by decide,by decide,by omega⟩
    have t : (y%9)%3≠0 := by rwa [Nat.mod_mod_of_dvd y (by decide : 3∣9)]
    have a : y%9=7 := by omega
    exact ⟨4,by decide,by decide,by rw [Nat.mul_mod,a];decide⟩
  obtain ⟨d,l,u,z⟩ := b
  refine ⟨(2^d*y-1)/3,d,by omega,u,?_⟩
  exact CodexBTrazo.construye (show 0<d by omega) (by rw [pow_zero];omega)

theorem extra (v : y%3≠0) (k : ℕ) :
    ∃ x d, x%3≠0 ∧ d≤4*k ∧ Trazo d k x y := by
  induction k with
  | zero => exact ⟨y,0,v,le_rfl,by simp [Trazo,iterar,peso]⟩
  | succ k ih =>
    obtain ⟨x,d,h,b,g⟩ := ih
    obtain ⟨u,t,c,l,r⟩ := cuatro h
    exact ⟨u,t+d,c,by omega,by rw [add_comm k 1];exact junta r g⟩

theorem parte (a : Bueno n w) (p : y%3≠0) (l : y<3^w) (u : y∉caros n w)
    (k : ℕ) (v : k≤n) :
    ∃ x d, x%3≠0 ∧ d≤22392*n+1 ∧ Trazo d (w-k) x y := by
  unfold Bueno at a
  obtain ⟨i,j,e,z,h⟩ := rapido p l u
  obtain ⟨b,g⟩ := CodexBInversas.camino (1597*n) i
  have g' := junta g ((nulo j).mpr z)
  obtain ⟨x,d,o,f,c⟩ := extra (show (3*b+2)%3≠0 by omega) (w-k-7*(1597*n))
  refine ⟨x,d+(CodexBInversas.coste (1597*n) i+j),o,by omega,?_⟩
  have m := junta c g'
  rwa [show w-k-7*(1597*n)+(7*(1597*n)+0)=w-k by omega] at m

theorem ventana (k : 0<M) (L : ℕ) :
    ∃ N, ∀ n≥N, ∀ w, Bueno n w → ∀ y, y%3≠0 → y<3^w → y∉caros n w → Reloj M L n w y := by
  obtain ⟨W,f⟩ := todas k L
  obtain ⟨H,q⟩ := f W le_rfl
  refine ⟨W+H+1,?_⟩
  intro n l w a y p h u d j
  obtain ⟨z,r,b,e,g⟩ := parte a p h u W (by omega)
  have vz : 0<z := by omega
  obtain ⟨t,v,s⟩ := q (d-r) (by omega) z b 0 (by rw [mul_zero];positivity)
  refine ⟨t,v,?_⟩
  intro i m c o
  have y' := junta (s i m c o) g
  unfold Bueno at a
  rwa [Nat.sub_add_cancel (by omega : r≤d),Nat.add_sub_of_le (by omega : W≤w)] at y'

end CodexBRelojMitad
#print axioms CodexBRelojMitad.cuatro
#print axioms CodexBRelojMitad.parte
#print axioms CodexBRelojMitad.ventana
