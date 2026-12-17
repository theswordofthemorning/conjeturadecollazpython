/- Una lectura completa de la huella no trivial mediante un prefijo
   ordinario con horizonte calculado en la última entrada. -/
import VentanaExacta
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal
open VisitaFuente (Previa Z)
variable {a x s t n i j H : Nat}

theorem exacta (g : 0<a) (p : Fuente n s) : Hoja a s ↔ Ventana a n :=
  ⟨necesaria g p,suficiente g p⟩

theorem prefijo (g : 0<x) (p : Fuente n s) :
    Hojas H x s ↔ ∃ i, i≤H+limite (iterar H x) ∧ iterar (i+2) x=Z n := by
  constructor
  · rintro ⟨j,r,u⟩
    obtain ⟨i,b,v⟩ := necesaria (positivo g j) p u
    have l := tiempo g r
    refine ⟨j+i,by omega,?_⟩
    rw [sumar (j+i) 2,sumar j i]
    exact VisitaFuente.dos.mp v
  rintro ⟨i,y,v⟩
  rw [sumar i 2] at v
  have w : Previa n (iterar i x) := VisitaFuente.dos.mpr v
  by_cases r : i≤H
  · exact ⟨i,r,VisitaFuente.recupera p w⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show H≤i by omega)
  rw [sumar] at w
  exact ⟨H,Nat.le_refl _,suficiente (positivo g H) p ⟨j,by omega,w⟩⟩

theorem base (g : 0<x) : Hojas H x 1 ↔ SelectorFinal.ult (iterar H x)=1 := by
  have u := positivo g H
  constructor
  · intro p
    obtain ⟨i,r⟩ := SelectorFinal.extremo g p
    have l : iterar i 1≤2 := by
      clear r
      induction i with
      | zero => change 1≤2; omega
      | succ i ih =>
        rw [sumar i 1]
        change T (iterar i 1)≤2
        unfold T; split <;> omega
    have h := RelojFuente.limite (positivo (by omega : 0<1) i) r
    have t := (clase (SelectorFinal.positivoUlt u)).mp (SelectorFinal.hoja u).2
    rcases t with t|⟨v,_⟩
    · exact t
    omega
  intro h
  exact ⟨H,Nat.le_refl _,h ▸ SelectorFinal.hoja u⟩

end PlazoHojas
#print axioms PlazoHojas.exacta
#print axioms PlazoHojas.prefijo
#print axioms PlazoHojas.base
