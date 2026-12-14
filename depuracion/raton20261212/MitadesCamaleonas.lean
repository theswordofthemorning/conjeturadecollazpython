/- En los tres niveles de peso la comparación de mitades no se anula. -/
import SeparacionRangos
import TresNiveles

namespace Camaleonas
open Salidas TresUnos

def NivelDePeso (j q : Nat) :=
  ∃ k, 0<k ∧ ((j=654*k ∧ q=412*k) ∨ (j=569*k ∧ q=378*k) ∨ (j=449*k ∧ q=330*k))

def defectos (j x : Nat) := diferencias (j/2) x (iterar (j/2) x)

theorem ciclo_chico (h : Nat) : (iterar h 1=1 ∨ iterar h 1=2) ∧
    (iterar h 2=1 ∨ iterar h 2=2) ∧ 2*peso h 1≤h+1 ∧ 2*peso h 2≤h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [iterar,iterar,peso,peso,show T 1=2 by decide,show T 2=1 by decide]
    omega

theorem repite {y h : Nat} (hr : iterar h y=y) (m : Nat) : iterar (h*m) y=y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,sumar,ih,hr]

theorem frecuencia_periodo {y h : Nat} (hy : 0<y) (hh : 0<h) (hr : iterar h y=y) :
    19*peso h y ≤ 12*h ∧ (63*h≤100*peso h y ∨ 2*peso h y≤h+1) := by
  constructor
  · have hm := (Dirigir.producto h y).1
    rw [hr] at hm
    have ha := Nat.le_of_mul_le_mul_right hm hy
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    calc
      2^(19*peso h y) ≤ (3^12)^(peso h y) := by
        rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
      _ = (3^(peso h y))^12 := by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
      _ ≤ (2^h)^12 := Nat.pow_le_pow_left ha 12
      _ = 2^(12*h) := by rw [←Nat.pow_mul,Nat.mul_comm]
  · by_cases hu : FrecuenciaSesentaTres.Antes y (h+80)
    · obtain ⟨i,_,hi⟩ := hu
      have he := repite hr i
      have hs := Nat.le_mul_of_pos_left i hh
      rw [show h*i=i+(h*i-i) by omega,sumar,hi] at he
      have hc := (ciclo_chico (h*i-i)).1
      rw [he] at hc
      right
      rcases hc with rfl|rfl <;> have := ciclo_chico h <;> omega
    · have hm := (FrecuenciaSesentaTres.producto hy hu).2
      rw [hr] at hm
      exact Or.inl ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (Nat.le_of_mul_le_mul_right hm (Nat.pow_pos hy)))

theorem partir_peso (j x : Nat) :
    peso (j/2) x + peso (j/2) (iterar (j/2) x) ≤ peso j x ∧
    peso j x ≤ peso (j/2) x + peso (j/2) (iterar (j/2) x) + 1 := by
  have he : peso j x = peso (j/2) x + peso (j/2) (iterar (j/2) x) +
      peso (j%2) (iterar (j/2+j/2) x) := by
    rw [←InicioTernario.peso_suma,←InicioTernario.peso_suma,show j/2+j/2+j%2=j by omega]
  have := Dirigir.peso_le (j%2) (iterar (j/2+j/2) x)
  omega

theorem mitades_distintas {j x : Nat} (hx : 0<x) (hn : NivelDePeso j (peso j x)) :
    Distintas (j/2) x (iterar (j/2) x) := by
  obtain ⟨k,hk,ht⟩ := hn
  by_cases hr : iterar (j/2) (iterar (j/2) x) = iterar (j/2) x
  · right
    have hh : 0<j/2 := by omega
    have := frecuencia_periodo (CambiosFantasma.positivo hx _) hh hr
    have := partir_peso j x
    omega
  · exact Or.inl (Ne.symm hr)

theorem medio_peso {j x D : Nat} (hd : defectos j x≤D) :
    2*peso (j/2) x≤peso j x+D ∧ peso j x≤2*peso (j/2) x+D+1 := by
  unfold defectos at hd
  have := partir_peso j x
  have := diferencia_pesos (j/2) x (iterar (j/2) x)
  omega

#print axioms frecuencia_periodo
#print axioms mitades_distintas
#print axioms medio_peso
end Camaleonas
