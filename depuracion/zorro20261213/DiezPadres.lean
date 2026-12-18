/- El mismo parámetro q de los diez padres. Tres hojas comunes, dos de
   ellas con reunión a tiempo variable. Sin Mathlib. -/
import Reinicios
import Conservacion

namespace DiezPadres
open Salidas Cimas Conservacion

def Viene (n q : Nat) : Prop :=
  0 < q ∧ 27*q < 25*n ∧ iterar 16 n + 1 = 3*q

def Enlace (n : Nat) : Prop := ∃ m, 0 < m ∧ m < n ∧ Reune n m

def Fila (r q : Nat) : Prop :=
  0 < q ∧ 27*q < 25*r ∧ iterar 16 r + 1 = 3*q ∧ Reinicios.peso 16 r = 11

def diez : List (Nat × Nat) :=
  [(212383,191362), (68347,61584), (142075,128014), (355483,320298),
   (429211,386728), (119899,108033), (188443,169792), (193627,174463),
   (424603,382576), (325567,293343)]

theorem filas : ∀ p ∈ diez, Fila p.1 p.2 := by
  simp only [diez,List.mem_cons,List.not_mem_nil,or_false]
  intro p h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst p <;> unfold Fila <;> decide +kernel

theorem alza {k r s z : Nat} (h : iterar k r = z ∧ Reinicios.peso k r = s)
    (b t : Nat) :
    iterar k (r+2^k*b*t) = z + (3^s*b)*t := by
  rw [Nat.mul_assoc,(Reinicios.alzar k r (b*t)).1,h.1,h.2,Nat.mul_assoc]

theorem todos {r q : Nat} (p : (r,q) ∈ diez) (t : Nat) :
    Viene (r+589824*t) (q+531441*t) := by
  have h : Fila r q := filas (r,q) p
  obtain ⟨pos,men,centro,peso⟩ := h
  have e := alza (s:=11) (k:=16) (r:=r) (z:=iterar 16 r) ⟨rfl,peso⟩ 9 t
  change iterar 16 (r+589824*t) = iterar 16 r + 1594323*t at e
  unfold Viene
  omega

theorem comun {n q b : Nat} (h : Viene n q) (p : 0 < b) (m : 25*b ≤ 27*q)
    (e : Reune (3*q-1) b) : Enlace n := by
  obtain ⟨i,j,u⟩ := e
  have hi := h.2.2
  have hq : iterar 16 n = 3*q-1 := by omega
  exact ⟨b,p,by have := h.2.1; omega,16+i,j,by rw [sumar,hq,u]⟩

theorem dos {n q b d i j : Nat} (h : Viene n q)
    (mb : 0 < b ∧ 25*b ≤ 27*q) (md : 0 < d ∧ 25*d ≤ 27*q)
    (e : Certifica (iterar i b) (iterar 14 (3*q-1)) (iterar j d)) :
    Enlace n := by
  obtain ⟨k,hk⟩ := visita e
  rcases hk with u|u
  · exact comun h mb.1 mb.2 ⟨14+k,i+k,by rw [sumar,sumar i,u]⟩
  · exact comun h md.1 md.2 ⟨14+k,j+k,by rw [sumar,sumar j,u]⟩

theorem tres_hojas (n t : Nat) (r : Nat)
    (hr : r=3392 ∨ r=6400 ∨ r=11584) (hn : Viene n (r+16384*t)) :
    Enlace n := by
  rcases hr with rfl|rfl|rfl
  · apply dos (b:=1358+6561*t) (d:=3391+16384*t) (i:=0) (j:=14) hn
      (by omega) (by omega)
    have a := alza (k:=14) (r:=10175) (s:=8) (z:=4075) (by decide +kernel) 3 t
    have b := alza (k:=14) (r:=3391) (s:=10) (z:=12226) (by decide +kernel) 1 t
    change iterar 14 (10175+49152*t) = 4075+19683*t at a
    change iterar 14 (3391+16384*t) = 12226+59049*t at b
    refine Or.inr (Or.inl ?_)
    rw [show 3*(3392+16384*t)-1 = 10175+49152*t by omega,a,b,iterar]
    unfold Uno
    omega
  · apply dos (b:=5125+13122*t) (d:=6399+16384*t) (i:=1) (j:=14) hn
      (by omega) (by omega)
    have a := alza (k:=14) (r:=19199) (s:=9) (z:=23066) (by decide +kernel) 3 t
    have b := alza (k:=14) (r:=6399) (s:=11) (z:=69200) (by decide +kernel) 1 t
    change iterar 14 (19199+49152*t) = 23066+59049*t at a
    change iterar 14 (6399+16384*t) = 69200+177147*t at b
    refine Or.inr (Or.inr ?_)
    rw [show 3*(6400+16384*t)-1 = 19199+49152*t by omega,a,b,iterar,
      paso (7688+19683*t) (by omega),iterar]
    unfold Dos
    omega
  · apply dos (b:=9277+13122*t) (d:=11583+16384*t) (i:=1) (j:=14) hn
      (by omega) (by omega)
    have a := alza (k:=14) (r:=34751) (s:=9) (z:=41750) (by decide +kernel) 3 t
    have b := alza (k:=14) (r:=11583) (s:=11) (z:=125252) (by decide +kernel) 1 t
    change iterar 14 (34751+49152*t) = 41750+59049*t at a
    change iterar 14 (11583+16384*t) = 125252+177147*t at b
    refine Or.inr (Or.inr ?_)
    rw [show 3*(11584+16384*t)-1 = 34751+49152*t by omega,a,b,iterar,
      paso (13916+19683*t) (by omega),iterar]
    unfold Dos
    omega

#print axioms filas
#print axioms todos
#print axioms comun
#print axioms tres_hojas
end DiezPadres
