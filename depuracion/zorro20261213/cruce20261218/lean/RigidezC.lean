import Rigidez

/-!
  Si el punto común es par, dar un paso más en C sincroniza ambos
  mapas con una fecha de T. Si es impar, ya están sincronizados.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}
variable {s t : ℕ}

def extra (z : ℕ) : ℕ := if z%2=0 then 1 else 0

theorem alineado (x t : ℕ) : ∃ i, clock x i = clock x t + extra (collatz^[clock x t] x) := by
  rw [ordinary,extra]
  split
  · refine ⟨t+1,?_⟩
    rw [clock_step]
    omega
  · exact ⟨t,rfl⟩

theorem alinea (x s : ℕ) : ∃ i, clock x i = s+extra (collatz^[s] x) := by
  obtain ⟨t,_,h⟩ := covers_time (x:=x) (t:=s) (by unfold clock; omega : s ≤ clock x s)
  rcases h with e|e
  · rw [e]; exact alineado _ _
  rcases Nat.mod_two_eq_zero_or_one (advance x t) with hp|hp
  · have he : s=clock x (t+1) := by rw [e,clock_step,hp,add_zero]
    rw [he]; exact alineado _ _
  refine ⟨t+1,?_⟩
  rw [e,clock_step,hp,Function.iterate_succ_apply',ordinary,extra]
  rw [show collatz (advance x t)=3*advance x t+1 by rw [collatz,ite_eq_right (by omega)],
    ite_eq_left (by omega)]

theorem reloj_crece (x : ℕ) (hi : i < j) : clock x i < clock x j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi.le
  have : 0<k := by omega
  rw [hk,clock,clock,joint]
  omega

def TempranoC (E : ℝ) (u s : ℕ) : Prop := speed*s+55*E ≤ Real.log u

theorem Reserva.hora (h : Reserva E a b u x) (hs : TempranoC E u s)
    (he : clock x i = s+extra (collatz^[s] x)) : Temprano E u i := by
  have h1 : speed*clock x i ≤ speed*s+1 := by
    have h0 : clock x i ≤ s+1 := by rw [he]; unfold extra; split <;> omega
    have h2 : (clock x i:ℝ) ≤ s+1 := by exact_mod_cast h0
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0≤speed by linarith only
      [speed_bounds.1]),speed_bounds.2]
  obtain ⟨_,r,hu,ha⟩ := h.perfil
  have hl := abs_le.mp (clock_error (ha r le_rfl))
  unfold TempranoC at hs
  have hj : i ≤ r := by
    by_contra! hi
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reloj_crece x hi).le)
      (show 0≤speed by linarith only [speed_bounds.1])
    linarith only [hs,h.compara.1,hu,hl,h.amplitud,h1,hh]
  have hv := abs_le.mp (clock_error (ha i hj))
  have hw := abs_le.mp (ha i hj).1
  unfold Temprano
  linarith only [hv,hw,hs,h.amplitud,h1]

theorem simultaneas (h : Reserva E a b u x) (g : Reserva E c d u y)
    (hs : TempranoC E u s) (ht : TempranoC E u t) (he : collatz^[s] x=collatz^[t] y) :
    ∃ i j, Temprano E u i ∧ Temprano E u j ∧ advance x i=advance y j ∧
      Iguales a x i c y j ∧ clock x i+t=clock y j+s := by
  obtain ⟨i,hi⟩ := alinea x s
  obtain ⟨j,hj⟩ := alinea y t
  have h1 := h.hora hs hi
  have h2 := g.hora ht hj
  have h3 : advance x i=advance y j := by
    rw [←ordinary,←ordinary,hi,hj,Nat.add_comm s,Nat.add_comm t,
      Function.iterate_add_apply,Function.iterate_add_apply,he]
  rw [he] at hi
  exact ⟨i,j,h1,h2,h3,rigidez h g h1 h2 h3,by omega⟩

theorem ordinarias (h : Reserva E (3^a) b u x) (g : Reserva E (3^c) d u y)
    (hs : TempranoC E u s) (ht : TempranoC E u t) (he : collatz^[s] x=collatz^[t] y) :
    a+s=c+t := by
  obtain ⟨i,j,_,_,_,hu,hk⟩ := simultaneas h g hs ht he
  obtain ⟨h1,h2⟩ := sincronas hu
  unfold clock at hk
  omega

#print axioms alineado
#print axioms alinea
#print axioms reloj_crece
#print axioms Reserva.hora
#print axioms simultaneas
#print axioms ordinarias
end RelojesLibres
