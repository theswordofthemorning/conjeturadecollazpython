import CodexBCuatroEnlaces
import CodexBEscalaDeLaV

/- Codex B · Subfamilias con el origen 15 de la clasificación, en
   los dos padres 65535 y 327679 de la red. -/
namespace CodexBRectasConUnaV
open Salidas (T iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBCuatroViajeros (origen)
open CodexBAjusteEnlace (rectangulo_pos)
open CodexBLongitudDelVector (distancia precio)
open CodexBAlcanceDeUnRelevo (radio margen)
open CodexBCadenaDeRelevos (cadena)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {b m x y v n i j k : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure Lista (m b x : ℕ) : Prop where
  largo : 44≤m
  fondo : 2≤b
  origen15 : ∃ v, x=origen b v
  impares : 2^m∣x+1
  pares : 4∣iterar m x

theorem padres (a : Lista m b x) :
    x%589824=65535 ∧ (x/2)%589824=327679 ∧ viajero x ∧ viajero (x/2) ∧
    3^b≤x/2 ∧ x/2<x := by
  obtain ⟨v,t⟩ := a.origen15
  have l := a.largo
  have g : 2^17∣x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 17≤m)) a.impares
  have d : 9∣3^b*v := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 a.fondo) _
  unfold origen at t
  have f : x%589824=65535 := by omega
  have u : (x/2)%589824=327679 := by omega
  have v₁ : 0<v := by by_contra! w;rw [show v=0 by omega,mul_zero] at t;omega
  have := Nat.le_mul_of_pos_right (3^b) v₁
  refine ⟨f,u,?_,?_,by omega,by omega⟩
  · rw [viajero,f];decide +kernel
  rw [viajero,u];decide +kernel

def paso (m b : ℕ) := 2^(m-14)*3^(b-2)
def X (m b a n : ℕ) := 65535+589824*(a+paso m b*n)

theorem elige (h : 44≤m) (q : 2≤b) :
    ∃ a<paso m b, ∀ n, Lista m b (X m b a n) := by
  obtain ⟨a,_,e,c,f⟩ := rectangulo_pos
    (Nat.Coprime.pow 2 m (by decide : Nat.Coprime 2 3))
    (by decide : 0<1) (by positivity : 0<3^m) (by decide) le_rfl
  have p : 2^(m-4)*(e+1)≤2^(m-2) := by
    rw [show m-2=m-4+2 by omega,pow_add]
    exact Nat.mul_le_mul_left _ c
  obtain ⟨v,t,r,_,w⟩ := rectangulo_pos
    (Nat.Coprime.pow b (m-2) (by decide : Nat.Coprime 3 2))
    (by decide : 0<1) (by positivity : 0<2^(m-4)*(e+1)) (show 0<3^b by positivity) p
  have caso (n : ℕ) : Lista m b (origen b (v+2^(m-2)*n)) := by
    let z := e+1+4*(r+3^b*n)
    let x := origen b (v+2^(m-2)*n)
    have u₁ : 1+3^b*(v+2^(m-2)*n)=2^(m-4)*z := by
      rw [mul_add,←add_assoc,w,show (2:ℕ)^(m-2)=2^(m-4)*4 by
        rw [show m-2=m-4+2 by omega,pow_add];rfl]
      unfold z;ring
    have u₂ : x+1=2^m*z := by
      rw [show (2:ℕ)^m=16*2^(m-4) by
        change 2^m=2^4*2^(m-4);rw [←pow_add,Nat.add_sub_of_le (by omega)],mul_assoc,←u₁]
      unfold x origen;ring
    have eq := ImparesSocio.racha u₂
    have s : 3^m*(e+1)=1+4*a := by rw [f,mul_add,mul_one,add_comm]
    unfold z at eq
    rw [mul_add,s,mul_left_comm (3^m)] at eq
    exact ⟨h,q,⟨_,rfl⟩,⟨_,u₂⟩,(by change 4∣iterar m x;omega)⟩
  have inicio := caso 0
  rw [mul_zero,add_zero] at inicio
  have f₀ := (padres inicio).1
  have u : origen b v=65535+589824*(origen b v/589824) := by
    rw [←f₀,Nat.mod_add_div]
  have escala : 589824*paso m b=16*(3^b*2^(m-2)) := by
    rw [paso,show (3:ℕ)^b=9*3^(b-2) by
      change 3^b=3^2*3^(b-2);rw [←pow_add,Nat.add_sub_of_le q],
      show (2:ℕ)^(m-2)=2^(m-14)*2^12 by rw [←pow_add];congr 1;omega]
    ring
  refine ⟨origen b v/589824,?_,fun n=>?_⟩
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0<589824)).mpr
    rw [mul_comm,escala,origen]
    have r := Nat.mul_le_mul_left (3^b) (show v+1≤2^(m-2) from t)
    rw [Nat.mul_succ] at r
    have : 0<3^b := by positivity
    omega
  rw [X,mul_add,←add_assoc,←u,←mul_assoc,escala]
  have o : origen b v+16*(3^b*2^(m-2))*n=origen b (v+2^(m-2)*n) := by
    unfold origen;ring
  rw [o]
  exact caso n

end CodexBRectasConUnaV
#print axioms CodexBRectasConUnaV.padres
#print axioms CodexBRectasConUnaV.elige
