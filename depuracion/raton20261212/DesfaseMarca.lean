/- Un desfase dado respecto del mismo centro sólo admite una clase bajo el presupuesto. -/
import FechasMarca

namespace Extensiones
open Salidas TresUnos

def Dentro (b t : Nat) := 2*(2^t*iterar t (U b)) < 3*(3^peso t (U b)*U b)
def volumen (b t : Nat) := 8*(2^t*iterar t (U b))

theorem encerrar {b t : Nat} (hb : 0<b) (hp : Dentro b t) :
    8*3^ajustado b t ≤ 9*volumen b t ∧ 2*volumen b t < 3*3^ajustado b t := by
  have hh := (PodaM.intervalo t (U b)).1
  have hg := Nat.mul_le_mul_left (3^peso t (U b)) (show 1≤U b from positivo_u hb)
  rw [Nat.mul_one] at hg
  unfold volumen ajustado
  unfold Dentro at hp
  rw [Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,←nueve,Nat.mul_comm (8*U b+1),
    Nat.mul_add (3^_),Nat.mul_left_comm (3^_) 8,Nat.mul_one]
  have := Nat.pow_pos (n:=peso t (U b)) (by decide : 0<3)
  constructor <;> omega

theorem pareja_volumen {a b t u : Nat} (ha : 0<a) (hb : 0<b) (ht : Dentro a t) (hu : Dentro b u) :
    64*3^(ajustado a t+ajustado b u) ≤ 81*(volumen a t*volumen b u) ∧
    4*(volumen a t*volumen b u) < 9*3^(ajustado a t+ajustado b u) := by
  obtain ⟨h1,h2⟩ := encerrar ha ht
  obtain ⟨h3,h4⟩ := encerrar hb hu
  have hp := Nat.mul_le_mul h1 h3
  have hq := Nat.mul_lt_mul_of_lt_of_lt h2 h4
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 9,←Nat.pow_add] at hp
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 3,←Nat.pow_add] at hq
  exact ⟨hp,hq⟩

theorem obligar_peso {x a b : Nat} (ha : 64*3^a≤81*x) (hb : 4*x<9*3^b) : a≤b := by
  by_cases h : a≤b
  · exact h
  have := Nat.pow_le_pow_right (by decide : 0<3) (show b+1≤a by omega)
  rw [Nat.pow_succ] at this
  omega

theorem desfase_unico {i b c t u w v : Nat} (hi : 0<i) (hb : 0<b) (hc : 0<c)
    (ht : Dentro i t) (hu : Dentro b u) (hw : Dentro i w) (hv : Dentro c v)
    (he : iterar t (U i)=iterar u (U b)) (hf : iterar w (U i)=iterar v (U c))
    (hd : t+v=u+w) : Comparten b c := by
  have hh : volumen i t*volumen c v = volumen b u*volumen i w := by
    unfold volumen
    rw [he,hf,Nat.mul_mul_mul_comm 8,Nat.mul_mul_mul_comm 8 (2^u*_),
      Nat.mul_mul_mul_comm (2^t),Nat.mul_mul_mul_comm (2^u),←Nat.pow_add,←Nat.pow_add,hd]
  have ha := pareja_volumen hi hc ht hv
  have hg := pareja_volumen hb hi hu hw
  rw [hh] at ha
  have hs := Nat.le_antisymm (obligar_peso ha.1 hg.2) (obligar_peso hg.1 ha.2)
  refine ⟨u+w,?_⟩
  unfold ajustado at hs
  simp only [marca,Prod.mk.injEq]
  constructor
  · conv => lhs; rw [sumar,←he,←sumar]
    conv => rhs; rw [←hd,Nat.add_comm t v,sumar,←hf,←sumar,Nat.add_comm]
  conv => lhs; rw [InicioTernario.peso_suma,←he]
  conv => rhs; rw [←hd,Nat.add_comm t v,InicioTernario.peso_suma,←hf]
  have hx := InicioTernario.peso_suma t w (U i)
  rw [Nat.add_comm t w,InicioTernario.peso_suma] at hx
  omega

theorem sin_cuatro {b c t : Nat} (hb : 0<b) (hc : 0<c) (ht : Dentro b t) (hu : Dentro c (t+4)) :
    iterar t (U b)≠iterar (t+4) (U c) := by
  intro he
  have hv : volumen c (t+4)=16*volumen b t := by
    unfold volumen
    rw [←he,Nat.pow_add,show 2^4=16 by decide]
    ac_rfl
  obtain ⟨h1,h2⟩ := encerrar hb ht
  obtain ⟨h3,h4⟩ := encerrar hc hu
  by_cases h : ajustado c (t+4)≤ajustado b t+2
  · have := Nat.pow_le_pow_right (by decide : 0<3) h
    rw [Nat.pow_add] at this
    omega
  have := Nat.pow_le_pow_right (by decide : 0<3)
    (show ajustado b t+3≤ajustado c (t+4) by omega)
  rw [Nat.pow_add] at this
  omega

end Extensiones

#print axioms Extensiones.encerrar
#print axioms Extensiones.pareja_volumen
#print axioms Extensiones.desfase_unico
#print axioms Extensiones.sin_cuatro
