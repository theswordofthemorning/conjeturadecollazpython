/- Dos residuos para salir por la pareja con diferencia constante. -/
import SalidaPesos
namespace SalidaIndice
open Salidas TresUnos SeparacionP SieteRelojes FijoP

def testigo (c : Nat) := if c=3 then
  7685436522071232860824774728742664526398228131259841038507529666777344783927
  else 7826302302484666355

def Valido (c : Nat) :=
  testigo c%2=1 ∧ testigo c<2^(pasos c) ∧
  Alineado (pasos c) (testigo c-1) (3^(distancia c)*testigo c-1) 0 (distancia c) 0

instance (c : Nat) : Decidable (Valido c) := by
  unfold Valido Alineado
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem fichas : Valido 3 ∧ Valido 5 := by decide +kernel

theorem ficha {c : Nat} (hc : c=3 ∨ c=5) : Valido c := by
  rcases hc with rfl|rfl
  · exact fichas.1
  exact fichas.2

theorem unir {c x y : Nat} (hc : c=3 ∨ c=5) (hy : (y+1)%2^(pasos c)=testigo c)
    (hx : x+1=3^(distancia c)*(y+1)) :
    iterar (pasos c) x=iterar (pasos c) y := by
  obtain ⟨ht,_,ha⟩ := ficha hc
  let v := (y+1)/2^(pasos c)
  have he : y+1=testigo c+2^(pasos c)*v := by
    unfold v
    rw [←hy,Nat.mod_add_div]
  have hh : 0<testigo c := by omega
  have hg := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=distancia c)) hh
  rw [he,Nat.mul_add] at hx
  have hl := (levantar ha v).1
  rw [Nat.zero_add,Nat.pow_zero,Nat.one_mul,show testigo c-1+2^(pasos c)*v=y by omega,
    show 3^(distancia c)*testigo c-1+3^(distancia c)*(2^(pasos c)*v)=x by omega] at hl
  exact hl.symm

def Residuo (c k n : Nat) :=
  (3^(desfase c k-distancia c)*n)%2^(pasos c)=testigo c

theorem elegir {c : Nat} (hc : c=3 ∨ c=5) (k : Nat) :
    ∃ p, p<2^(pasos c) ∧ p%2=1 ∧ ∀ j, Residuo c k (p+2^(pasos c)*j) := by
  have hp : 1≤pasos c := by unfold pasos; split <;> decide
  let a := 3^(desfase c k-distancia c)
  have ho : a%2=1 := by unfold a; rw [Nat.pow_mod]; simp
  obtain ⟨ht,hl,_⟩ := ficha hc
  obtain ⟨p,hu,he⟩ := Dirigir.hay_resto _ 0 a _ ho hl
  rw [Nat.zero_add] at he
  have ht' := congrArg (·%2) he
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hp),Nat.mul_mod,ho,
    Nat.one_mul,Nat.mod_mod,ht] at ht'
  refine ⟨p,hu,ht',?_⟩
  intro j
  unfold Residuo
  rw [Nat.mul_add,Nat.mul_left_comm _ (2^(pasos c)),Nat.add_mul_mod_self_left]
  exact he

#print axioms fichas
#print axioms elegir


theorem posiciones {d : Nat} (hd : 1≤d) (hu : d≤7) (r t : Nat) :
    iterar (tiempo r) (punto r t)=2+z r t ∧
    iterar (tiempo r) (destino (punto r t) d)=1+3^(grupo d)*z r t := by
  obtain ⟨ha,hp,h⟩ := vuelta r
  obtain ⟨hb,hq⟩ := h ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hb hq
  have he : 3^(426+r)*(27*9^12*Q (815+2*r) t)=z r t := by
    rw [←Nat.mul_assoc,show 27*9^12=3^27 by decide,←Nat.pow_add,
      show 426+r+27=453+r by omega]
    rfl
  rw [punto_y,Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^_),
    trasladar,trasladar]
  unfold tiempo
  rw [ha,hp,he,hb,←Nat.mul_assoc (3^_) (9^d),show 9^d=3^(2*d) by rw [Nat.pow_mul],
    ←Nat.pow_add,hq,Nat.pow_add 3 (426+r) (grupo d),Nat.mul_comm (3^(426+r)) (3^(grupo d)),
    Nat.mul_assoc (3^(grupo d)),he]
  exact ⟨rfl,rfl⟩

theorem conectar {r t c d k n : Nat} (hc : c=3 ∨ c=5)
    (hd : 1≤d) (hu : d≤7) (hk : 460≤k) (hz : z r t+c=2^k*n)
    (hw : Residuo c k n) (he : Elegido c d) :
    iterar (tiempo r+(k+pasos c)) (punto r t)=
    iterar (tiempo r+(k+pasos c)) (destino (punto r t) d) := by
  obtain ⟨ha,hb⟩ := posiciones hd hu r t
  rw [sumar,sumar (tiempo r) _ (destino _ _),ha,hb,
    sumar k,sumar k _ (1+_)]
  obtain ⟨hv,_,hh⟩ := estado hc hd hu hk hz
  rw [if_pos he] at hh
  apply unir hc
  · rw [hh.1]
    exact hw
  rw [hv,hh.1,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega : distancia c≤desfase c k)]

#print axioms conectar
end SalidaIndice
