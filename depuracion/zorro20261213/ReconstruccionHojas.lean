/- La lectura ordinaria con límite variable también decide el 1.
   Un encuentro de huellas equivale a una coincidencia de visitas
   registradas o a dos lecturas de fondo. -/
import PuntoFinal
namespace PlazoHojas
open Salidas TerminalesHuella FuenteTerminal SelectorFinal
open VisitaFuente (Previa Z)
variable {a x y s t n H J : Nat}

noncomputable def fin (H x : Nat) := H+limite (iterar H x)
def Lista (H x n : Nat) := ∃ i, i≤fin H x ∧ iterar (i+2) x=Z n
def LeeUno (H x : Nat) := Fondo (iterar (fin H x) x)

theorem ultimo (g : 0<x) :
    Punto (ult (iterar H x)) (iterar (fin H x) x) := by
  rw [fin,sumar]
  exact punto (positivo g H)

theorem uno (g : 0<x) : Hojas H x 1 ↔ LeeUno H x := by
  rw [base g]
  unfold LeeUno
  rcases ultimo (H:=H) g with ⟨e,w⟩|⟨n,h,u⟩
  · exact iff_of_true e w
  have z := (FuenteTerminal.valor h).2
  unfold Fondo Previa at *
  omega

theorem destino (g : 0<x) (h : ¬LeeUno H x) :
    ∃ n, Fuente n (ult (iterar H x)) ∧ iterar (fin H x+2) x=Z n := by
  rcases ultimo (H:=H) g with ⟨_,w⟩|⟨n,p,v⟩
  · exact False.elim (h w)
  exact ⟨n,p,by rw [sumar]; exact VisitaFuente.dos.mp v⟩

theorem lectura (g : 0<x) :
    Hojas H x s ↔ (s=1 ∧ LeeUno H x) ∨ ∃ n, Fuente n s ∧ Lista H x n := by
  constructor
  · intro q
    by_cases h : s=1
    · subst s
      exact .inl ⟨rfl,(uno g).mp q⟩
    obtain ⟨i,w,v⟩ := q
    have u := (VecinasPrefijo.cota (positivo g i) (Classical.choose_spec v.1)).1
    obtain ⟨n,r⟩ := corresponde u v.2 h
    exact .inr ⟨n,r,(prefijo g r).mp ⟨i,w,v⟩⟩
  rintro (⟨rfl,w⟩|⟨n,p,u⟩)
  · exact (uno g).mpr w
  exact (prefijo g p).mpr u

theorem cruce (g : 0<x) (h : 0<y) :
    (∃ s, Hojas H x s ∧ Hojas J y s) ↔
      (LeeUno H x ∧ LeeUno J y) ∨ ∃ n, Lista H x n ∧ Lista J y n := by
  constructor
  · rintro ⟨s,p,q⟩
    rcases (lectura g).mp p with ⟨rfl,u⟩|⟨n,v,t⟩
    · exact .inl ⟨u,(uno h).mp q⟩
    exact .inr ⟨n,t,(prefijo h v).mp q⟩
  rintro (⟨u,v⟩|⟨n,p,q⟩)
  · exact ⟨1,(uno g).mpr u,(uno h).mpr v⟩
  obtain ⟨s,w⟩ := hay (a:=16*n+11) (by omega)
  exact ⟨s,(prefijo g w).mpr p,(prefijo h w).mpr q⟩

end PlazoHojas
#print axioms PlazoHojas.uno
#print axioms PlazoHojas.destino
#print axioms PlazoHojas.lectura
#print axioms PlazoHojas.cruce
