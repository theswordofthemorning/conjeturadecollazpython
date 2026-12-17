/- Si la fuente de un récord posterior ya alcanzaba un menor antes
   de la primera activación, las dos flechas no son consecutivas. -/
import VentanaRecord
namespace IntercalarPrecio
open Salidas TechoTerminal EmparejarTecho EmparejarFuente FuenteTerminal
open MinimosTecho SaltoMinimo TerminalesHuella
variable {n k l s t x m M y i : Nat}

theorem previo (b : l<n) : ¬Pierde (24*n+16) (18*l+13) := by
  intro p
  have g : Red (24*n+16) (18*l+13) (16*l+11) :=
    .unir (.vuelta (.baja (by omega) (by omega) (ramaD l)))
      (.baja (by omega) (by omega) (ramaR l))
  have := p.1.2.2 _ g
  omega

theorem salta (f : Fuente n s) (p : Activa M s t) (g : ¬Pierde (24*n+16) x) :
    t≠x := by
  rintro rfl
  obtain ⟨k,v,q,_⟩ := p
  rw [FuenteTerminal.indice f v] at g
  exact g q

theorem intermedia (f : Fuente n s) (p : Activa M s t)
    (g : ¬Pierde (24*n+16) x) (r : EmparejarTecho.Ruta M i t x) :
    ∃ y j, Activa M t y ∧ EmparejarTecho.Ruta M j y x := by
  cases i with
  | zero => exact False.elim (salta f p g r)
  | succ i =>
    obtain ⟨y,a,q⟩ := r
    exact ⟨y,i,a,q⟩

theorem porValor {n z : Nat} (p : Terminal z)
    (r : VecinasPrefijo.FinImpar z (36*n+27)) : Fuente n z := by
  obtain ⟨s,f⟩ := hay (a:=16*n+11) (by omega)
  have v := mismoValor p f.2 r (valor (n:=n) f).1
  rwa [v]

theorem fuente (a : Nat) : Fuente (729*a+9) (7776*a+103) := by
  have w : VecinasPrefijo.FinImpar (7776*a+103) (36*(729*a+9)+27) :=
    ⟨3,972*a+13,by omega,by omega,by omega⟩
  apply porValor _ w
  exact (clase (by omega)).mpr (Or.inr ⟨by omega,_,w,by omega⟩)

theorem impedimento (a : Nat) : ¬Pierde (24*(512*a+6)+16) (7776*a+103) := by
  rw [show 7776*a+103=18*(432*a+5)+13 by omega]
  exact previo (by omega)

theorem noJuntas (a : Nat) (f : Fuente (512*a+6) s)
    (g : Fuente (729*a+9) x) : ¬Par s x := by
  rw [unica g (fuente a)]
  rintro ⟨j,v,q⟩
  rw [← FuenteTerminal.indice f v] at q
  exact impedimento a q

end IntercalarPrecio
#print axioms IntercalarPrecio.previo
#print axioms IntercalarPrecio.intermedia
#print axioms IntercalarPrecio.fuente
#print axioms IntercalarPrecio.noJuntas
