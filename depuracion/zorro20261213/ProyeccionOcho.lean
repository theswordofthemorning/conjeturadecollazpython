/- Cortar una visita en dos partes. La longitud de la cadena y el peso
   del prefijo se cobran en cifras ternarias. -/
import SaltoOcho
import VeinticincoOrigenes
namespace ProyeccionOcho
open Salidas RaicesGrafo TresUnos HuellaPrefijo VecinasPrefijo DesplazarHuella

theorem duplicar {d t : Nat} (p : Cambio d t) (j : Nat) : Cambio d (2^j*t) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact .paso ih (Or.inl rfl)

theorem corta {j : Nat} (p : Desde (iterar j 704) 88) : peso j 704=0 := by
  by_cases h : j<4
  · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤j)
  rw [sumar] at p
  exact False.elim (OchoHuella.siempre (by decide +kernel : OchoHuella.limpia 13 44=true) k p)

theorem crecimiento {b j c d t : Nat} (p : iterar j b=c)
    (h : d*(c+1)≤3^peso j b*t*89) : b*d≤89*(2^j*t) := by
  have v := (VeinticincoOrigenes.escala j b).2
  rw [p] at v
  have u := Nat.mul_le_mul_right d v
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm c d] at u
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ 89,Nat.mul_left_comm 89] at h
  have w := Nat.mul_le_mul_left (2^j) (show d*c≤3^peso j b*(89*t) by omega)
  rw [Nat.mul_left_comm (2^j) (3^_),Nat.mul_left_comm (2^j) 89] at w
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans u w) (by exact Nat.pow_pos (by decide))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
theorem comparar {l a d b j t : Nat} (lado : Lado l a)
    (e : a=b+2^j*(81*t)) (h : Desde (iterar j b) 88)
    (u : b*d≤89*(2^j*(81*t))) (w : Cambio d (3^peso j b*(81*t))) :
    8*(88+d)≤9*l+2 := by
  have m : Huella j b 88 := ⟨j,Nat.le_refl _,h⟩
  rw [Nat.mul_left_comm] at e
  rw [Nat.mul_left_comm (2^j)] at u
  rcases lado with p|p
  · have v : Lado (b/9) b := Or.inl (by omega)
    have r := OchoHuella.minimo v m
    by_cases g : b=704
    · subst b
      rw [corta h,Nat.pow_zero,Nat.one_mul] at w
      have s := duplicar w j
      rw [Nat.mul_left_comm] at s
      rw [Nat.mul_comm 704] at u
      have := SaltoOcho.ocho s (by omega)
      omega
    have := Nat.mul_le_mul_right d (by omega : 713≤b)
    omega
  have v : Lado (b/81) b := Or.inr (by omega)
  have r := OchoHuella.minimo v m
  by_cases g : b=6338
  · subst b
    exact False.elim (OchoHuella.siempre (by decide +kernel : OchoHuella.limpia 38 6338=true) j h)
  have := Nat.mul_le_mul_right d (by omega : 6419≤b)
  omega

theorem necesario {l a j n d : Nat} (p : Lado l a)
    (q : Camino (iterar j a) n (88+d)) (f : 4∣d)
    (u : 3^(peso j a+4+n)∣d) : 8*(88+d)≤9*l+2 := by
  have g : Bin 88 d := by obtain ⟨r,rfl⟩ := f; exact par (by decide)
  obtain ⟨c,e,s,h,_,k,v,t,w⟩ := camino (by decide : 1<88) q g _ u
  obtain ⟨r,rfl⟩ := k
  rw [Nat.pow_add,Nat.mul_assoc (3^peso j a) (3^4) r] at h v w
  obtain ⟨b,_,z,y,o⟩ := RachaDerecha.quitar (by omega : 0<c) h
  rw [← o] at v w
  have i : Desde (iterar j b) 88 := by rw [y]; exact ⟨_,_,s,Or.inl rfl⟩
  exact comparar (t:=r) p z i (crecimiento y v) w

#print axioms corta
#print axioms crecimiento
#print axioms comparar
#print axioms necesario
end ProyeccionOcho
