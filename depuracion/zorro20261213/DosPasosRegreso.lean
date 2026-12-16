/- Las dos posibilidades para los últimos dos pasos antes de x_j
   aportan la misma unión de etiquetas. -/
import QuitarCuatro
namespace DosPasosRegreso
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales
open EtiquetasRegreso

variable {s : Nat}

theorem doble (j : Nat) : Hoja (16*j+3) s ↔ Hoja (8*j+1) s := by
  have g : FinImpar (8*j+1) (12*j+3) := ⟨1,4*j+1,by omega,by omega,by omega⟩
  rw [show 16*j+3=2*(8*j+1)+1 by omega]
  exact HojasFuente.mitadDoble (by omega) g (by omega)

theorem vecino (j : Nat) : Ruta (8*j+1) (6*j+1) := by
  by_cases u : j=0
  · subst j; exact mismo _
  exact uno (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))

theorem doce (j : Nat) : Hoja (12*j+2) s ↔ Hoja (8*j+1) s := by
  have b : Baja (12*j+2) (8*j+1) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  refine ⟨fun h => ?_,FechasTerminales.paso b⟩
  obtain ⟨a,r,y⟩ := abrir b h
  unfold Baja at r
  rcases (show a=8*j+1 ∨ a=6*j+1 by omega) with rfl|rfl
  · exact y
  exact ⟨unir (vecino j) y.1,y.2⟩

theorem veinticuatro (j : Nat) :
    Hoja (24*j+5) s ↔ Hoja (8*j+1) s ∨ Hoja (9*j+2) s := by
  have p := tercera (s:=s) j
  rw [show T (16*j+3)=24*j+5 by unfold T;split <;> omega,
      show T (6*j+1)=9*j+2 by unfold T;split <;> omega,doble] at p
  exact p

theorem treintaSeis (j : Nat) :
    Hoja (36*j+8) s ↔ Hoja (8*j+1) s ∨ Hoja (9*j+2) s := by
  have b : Baja (36*j+8) (24*j+5) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  refine ⟨fun h => ?_,fun h => FechasTerminales.paso b ((veinticuatro j).mpr h)⟩
  obtain ⟨a,r,y⟩ := abrir b h
  unfold Baja at r
  rcases (show a=24*j+5 ∨ a=18*j+4 by omega) with rfl|rfl
  · exact (veinticuatro j).mp y
  rw [InicioArcoY.par (by omega) (by omega),show (18*j+4)/2=9*j+2 by omega] at y
  exact Or.inr y

theorem union {j x : Nat} (p : x=36*j+8 ∨ x=12*j+2) :
    Hojas 2 x s ↔ Hoja (8*j+1) s ∨ Hoja (9*j+2) s := by
  have t : iterar 2 x=9*j+2 := by
    change T (T x)=_
    unfold T;split <;> split <;> omega
  have k : Hojas 1 x s ↔ Hoja x s := by
    have u : ¬Nueva (iterar 0 x) := par (by change 0<x;omega) (by change x%2=0;omega)
    rw [quieta x s 0 u]
    constructor
    · rintro ⟨i,v,h⟩
      rwa [show i=0 by omega] at h
    exact fun h => ⟨0,Nat.le_refl _,h⟩
  change T (iterar 1 x)=9*j+2 at t
  rw [une x s 1,k,t]
  rcases p with rfl|rfl
  · rw [treintaSeis,or_assoc,or_self]
  rw [doce]

end DosPasosRegreso
#print axioms DosPasosRegreso.doce
#print axioms DosPasosRegreso.treintaSeis
#print axioms DosPasosRegreso.union
