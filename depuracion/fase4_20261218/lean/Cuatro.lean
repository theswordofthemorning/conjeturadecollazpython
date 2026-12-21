import Relevo

/-!
  Visitas con reloj libre. El umbral de precio es n y se conserva
  incluso al aplicar la alternativa de las tres cimas dos veces.
-/
namespace SegundaVuelta
open Salidas Cimas

variable {n a b h k u p q x y z v : ℕ}

def Bajo (n x : ℕ) : Prop := ∃ m, 0<m ∧ m<n ∧ Reune x m

theorem llevar (r : Reune x y) (barato : Bajo n y) : Bajo n x := by
  obtain ⟨m,h1,h2,hm⟩ := barato
  exact ⟨m,h1,h2,unir r hm⟩

theorem visita (hx : 0<x) (hn : x<n) (i : ℕ) (hi : iterar i x=y) :
    Bajo n y :=
  ⟨x,hx,hn,0,i,hi.symm⟩

theorem siguiente (hx : Bajo n x) (i : ℕ) (hi : iterar i x=y) : Bajo n y :=
  llevar (show Reune y x from ⟨0,i,hi.symm⟩) hx

theorem entre (hx : Bajo n x) (hz : Bajo n z) (hy : y=3*x+2) (he : z=9*x+8) :
    Bajo n y := by
  obtain ⟨s,r,e,hr⟩ := quita (show 0<x+1 by omega)
  rcases alterna x y z s r e (by omega) (by omega) hr with hl|hd
  · exact llevar ⟨s+2,s+2,hl⟩ hx
  · exact llevar ⟨s+2,s+2,hd⟩ hz

theorem tresVisitas (hh : 2≤h) (hu : 0<u)
    (hp : p=8^h*u) (hq : q=9^h*u) (he : 9*q=4*a+5) :
    iterar (3*h+4) (4*p-7)=a-2 ∧ iterar (3*h+3) (2*p-7)=a-6 ∧
    iterar (3*h+2) (p-10)=a-20 := by
  have p1 : 64≤8^h := Nat.pow_le_pow_right (by decide : 0<8) hh
  have p2 := Nat.mul_le_mul_left (8^h) hu
  have q1 : 81≤9^h := Nat.pow_le_pow_right (by decide : 0<9) hh
  have q2 := Nat.mul_le_mul_left (9^h) hu
  let d := q/4
  have hd : q=4*d+1 ∧ a=9*d+1 ∧ 20≤d := by unfold d; omega
  have v1 := repetir siete h (4*p-7) (4*u) (by rw [mul_left_comm]; omega)
  have v2 := repetir siete h (2*p-7) (2*u) (by rw [mul_left_comm]; omega)
  have v3 := repetir diez h (p-10) u (by omega)
  rw [mul_left_comm] at v1 v2
  rw [sumar,sumar (3*h) 3,sumar (3*h) 2]
  refine ⟨?_,?_,?_⟩
  · rw [iterar,paso (24*d-4) (by omega),iterar,paso (12*d-2) (by omega),
        iterar,paso (6*d-1) (by omega),iterar,paso (a-2) (by omega),iterar]
  · rw [iterar,paso (12*d-7) (by omega),iterar,paso (18*d-10) (by omega),
        iterar,paso (a-6) (by omega),iterar]
  · rw [iterar,paso (6*d-13) (by omega),iterar,paso (a-20) (by omega),iterar]

theorem cuatro (hn : n%65536=15775) (hv : Vuelta n k b) (hk : 3≤k)
    (he : 9^k*(8*b+2)=8*a+10) :
    Bajo n (a+1) ∧ Bajo n (a-2) ∧ Bajo n (a-6) ∧ Bajo n (a-20) := by
  obtain ⟨h1,h2,h3⟩ := pequeño hn hv he (by omega)
  refine ⟨visita h1 h2 _ h3,?_⟩
  obtain ⟨hl,hr⟩ := escala hn hv he
  cases k with
  | zero => omega
  | succ h =>
    rw [pow_succ',mul_assoc] at hl hr
    let u := 4*b+1
    let p := 8^h*u
    have hh : 2≤h := by omega
    have hu : 0<u := by unfold u; omega
    have h8 : 64≤8^h := Nat.pow_le_pow_right (by decide : 0<8) hh
    have h9 := Nat.mul_le_mul_left (8^h) hu
    have hp : 64≤p ∧ 4*p<n := by
      change 8*p<2*n at hl
      unfold p at *
      omega
    obtain ⟨v1,v2,v3⟩ := tresVisitas hh hu (p:=p) rfl rfl hr
    exact ⟨visita (by omega) (by omega) _ v1, visita (by omega) (by omega) _ v2,
           visita (by omega) (by omega) _ v3⟩

theorem dosLados (hn : n%65536=15775) (hv : Vuelta n k b) (hk : 3≤k)
    (he : 9^k*(8*b+2)=8*a+10) (ha : a%4=2) : Socio n := by
  obtain ⟨hd,hi,_,_⟩ := cuatro hn hv hk he
  obtain ⟨a',he',_,hx,_,_,_⟩ := segunda hn hv
  have e : a'=a := by omega
  subst a'
  let v := a/4
  have eq : a=4*v+2 := by unfold v; omega
  have l : iterar 2 (a-2)=v := by
    rw [iterar,paso (2*v) (by omega),iterar,paso v (by omega),iterar]
  have r : iterar 2 (a+1)=9*v+8 := by
    rw [iterar,paso (6*v+5) (by omega),iterar,paso (9*v+8) (by omega),iterar]
  have c : iterar (H k+2) n=3*v+2 := by
    rw [sumar,hx,iterar,paso (6*v+4) (by omega),iterar,paso (3*v+2) (by omega),iterar]
  exact llevar (show Reune n (3*v+2) from ⟨_,0,c⟩)
    (entre (siguiente hi 2 l) (siguiente hd 2 r) rfl rfl)

#print axioms tresVisitas
#print axioms cuatro
#print axioms dosLados
end SegundaVuelta
