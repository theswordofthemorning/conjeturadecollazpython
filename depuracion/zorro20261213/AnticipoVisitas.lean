/- Toda huella que evita la hoja 1 anticipa al menos una visita
   a 20 módulo 27 en fecha H+4 o posterior. -/
import EntreExtremos
namespace AnticipoVisitas
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal VisitaFuente
variable {x s n i H : Nat}

theorem reduce (h : 0<x) (q : T x%2=0) (p : Hoja (T (T x)) s) : Hoja x s := by
  by_cases v : x%2=0
  · have a : Baja x (T x) := Or.inl ⟨v,by unfold T; split <;> omega⟩
    have b : Baja (T x) (T (T x)) := Or.inl ⟨q,Salidas.paso _ (by omega)⟩
    exact FechasTerminales.paso a (FechasTerminales.paso b p)
  have y : T x=(3*x+1)/2 := Salidas.paso _ (by omega)
  have z : T (T x)=T x/2 := Salidas.paso _ (by omega)
  exact FechasTerminales.dobleD (by omega) (by omega) p

theorem cuatro (g : 0<x) (u : Primera (T (T x)) n i) (w : Fuente n s) : Hoja x s := by
  by_cases h : T x%2=0
  · exact reduce g h (primera (positivo g 2) u w)
  have z : Primera (T x) n (i+1) := adelanta.mpr ⟨imparLibre (by omega),u⟩
  by_cases a : x%2=0
  · exact FechasTerminales.paso (Or.inl ⟨a,by unfold T; split <;> omega⟩ : Baja x (T x))
      (primera (positivo g 1) z w)
  exact primera g (adelanta.mpr ⟨imparLibre (by omega),z⟩) w

theorem futuro (g : 0<x) (p : ¬Hoja x 1) :
    ∃ n i s, Primera (T (T x)) n i ∧ Fuente n s ∧ Hoja x s := by
  have u : ∃ i n, iterar (i+2) (T (T x))=Z n := by
    by_cases h : T x%2=0
    · obtain ⟨s,d,r,q⟩ := VisitaFuente.existe (x:=T (T x)) (positivo g 2)
      apply Classical.byContradiction
      intro v
      have e := (ausencia (positivo g 2) q).mpr v
      subst s
      exact p (reduce g h (final q))
    by_cases a : x%2=0
    · have z : Baja x (T x) := Or.inl ⟨a,by unfold T; split <;> omega⟩
      obtain ⟨s,d,r,q⟩ := VisitaFuente.existe (x:=T x) (positivo g 1)
      have e : s≠1 := by rintro rfl; exact p (FechasTerminales.paso z (final q))
      obtain ⟨i,n,y⟩ := Classical.byContradiction (fun v => e ((ausencia (positivo g 1) q).mpr v))
      cases i with
      | zero =>
        rw [sumar 0 2] at y
        have b : Previa n (T x) := dos.mpr y
        exact False.elim (h (par b))
      | succ i =>
        rw [abrir] at y
        exact ⟨i,n,y⟩
    obtain ⟨s,d,r,q⟩ := VisitaFuente.existe g
    have e : s≠1 := by rintro rfl; exact p (final q)
    obtain ⟨i,n,y⟩ := Classical.byContradiction (fun v => e ((ausencia g q).mpr v))
    match i with
    | 0 => exact False.elim (a (par (dos.mpr y : Previa n x)))
    | 1 => exact False.elim (h (par (dos.mpr y : Previa n (T x))))
    | i+2 =>
      rw [abrir,abrir] at y
      exact ⟨i,n,y⟩
  obtain ⟨_,_,v⟩ := u
  obtain ⟨i,n,z⟩ := primeraExiste v
  obtain ⟨s,w⟩ := hay (a:=16*n+11) (by omega)
  exact ⟨n,i,s,z,w,cuatro g z w⟩

theorem anticipo (g : 0<x) (p : ¬Hojas H x 1) :
    ∃ j n s, H+4≤j ∧ iterar j x=Z n ∧ Fuente n s ∧ Hojas H x s := by
  obtain ⟨n,i,s,u,w,h⟩ := futuro (positivo g H) (fun v => p ⟨H,Nat.le_refl _,v⟩)
  refine ⟨H+(i+4),n,s,by omega,?_,w,H,Nat.le_refl _,h⟩
  rw [sumar,abrir,abrir,sumar i 2]
  exact dos.mp u.1

end AnticipoVisitas
#print axioms AnticipoVisitas.cuatro
#print axioms AnticipoVisitas.futuro
#print axioms AnticipoVisitas.anticipo
