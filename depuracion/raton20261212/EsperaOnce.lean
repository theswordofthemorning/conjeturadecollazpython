/- El plazo de los enlaces y el plazo del encuentro son distintos. -/
import VeintitresOnce
import BarreraOnce

namespace Retiro
open Salidas SieteRelojes

theorem conserva {x y u v i j e f : Nat}
    (ha : iterar e x=iterar f y) (hb : iterar e u=iterar f v)
    (hc : iterar i y=iterar j v) :
    iterar (e+(i+(f-min i j)-f)) x=iterar (e+(j+(f-min i j)-f)) u := by
  rw [sumar,sumar e _ u,ha,hb,←sumar,←sumar,
      show f+(i+(f-min i j)-f)=i+(f-min i j) by omega,
      show f+(j+(f-min i j)-f)=j+(f-min i j) by omega,
      sumar,sumar j _ v,hc]

def Resto (y : Nat) := y%15=11 ∧ ¬Pares y ∧ ¬Impares y ∧ ¬Ternaria y

theorem queda {y B t : Nat} (hy : y%15=11) (hb : 53≤B) (ht : 27 ∣ t)
    (he : y+472=2^B*t) : Resto y := by
  have hd : 2^53 ∣ y+472 := by
    rw [he]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hb)
      (Nat.dvd_mul_right _ _)
  have hp : 27 ∣ y+472 := by rw [he]; exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
  refine ⟨hy,?_,?_,?_⟩
  · have hs := seguro472 hd (i:=0) (by decide)
    rw [Dirigir.destino_cero] at hs
    exact hs
  · have hpar : 2 ∣ y+472 := Nat.dvd_trans (by decide : 2 ∣ 2^53) hd
    clear hd hp he hy
    unfold Impares
    omega
  · rintro ⟨v,rfl⟩
    clear hd he hy
    unfold Origen Transporte.fila at hp
    omega

theorem espera {y B t i j d : Nat} (hd : 1≤d) (hu : d≤7) (ht : 0<t)
    (he : y+472=2^B*t) (hi : i+33≤B) (hj : j+33≤B) :
    iterar i y≠iterar j (destino y d) :=
  Fuego.prefijo (h:=472) (by decide) hd hu he ht hi hj

#print axioms conserva
#print axioms queda
#print axioms espera

theorem ejemplos (n : Nat) :
    ∃ y, y+472=2^(55+4*n)*81 ∧ Resto y := by
  have hp : 472<2^(55+4*n)*81 := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤55+4*n)
    omega
  have hm : 2^(55+4*n)*81%15=3 := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.mul_mod (2^55),Nat.pow_mod (2^4),
        show 2^4%15=1 by decide,Nat.one_pow]
  have he := Nat.sub_add_cancel (Nat.le_of_lt hp)
  exact ⟨_,he,queda (by omega) (by omega) (by decide) he⟩

#print axioms ejemplos

theorem ocho {x t : Nat} (hx : x%15=11) (ht : x+10=256*t) :
    let z := 27*t-1
    z%15=11 ∧ z<destino z 1 ∧ destino z 1<x ∧
    iterar 8 x=destino z 1 ∧ iterar 8 (destino x 1)=z ∧
    (Copa.Junta x (destino x 1) ↔ Copa.Junta z (destino z 1)) := by
  let z := 27*t-1
  have hy : z+1=2^0*(3^3*t) := by unfold z; omega
  have hc : Cruce 10 1 8 1 0 3 1 := by decide
  have hr := enlazar hc.2.2.2.1 (e:=8) ht hy
  have hs := enlazar hc.2.2.2.2 (e:=8) ht hy
  rw [Dirigir.destino_cero] at hr
  rw [show 1-1=0 by decide,Dirigir.destino_cero] at hs
  have hv := escala z 1
  refine ⟨?_,?_,?_,hr,hs,transferir hc ht hy⟩ <;> unfold z at hv hy <;> omega

#print axioms ocho
end Retiro
