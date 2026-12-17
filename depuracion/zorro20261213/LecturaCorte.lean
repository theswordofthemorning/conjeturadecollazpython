/- Las hojas de la fecha final son exactamente las hojas acumuladas
   que todavía son accesibles desde esa fecha, salvo ciclo no trivial. -/
import AnticipoVisitas
namespace LecturaCorte
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal VisitaFuente
open TrasladoBajadas RetornoFuente IntervaloVisitas SelectorFinal
variable {x y s t n i j d r H : Nat}

theorem corte (g : 0<x) (h : ¬Ciclica x) :
    Hoja (iterar H x) t ↔ Hojas H x t ∧ Alcanza (iterar H x) t := by
  refine ⟨fun v => ⟨⟨H,Nat.le_refl _,v⟩,0,v.1⟩,?_⟩
  rintro ⟨e,q⟩
  have u : Terminal t := by obtain ⟨_,_,v⟩ := e; exact v.2
  have p := positivo g H
  have b : Hojas 0 (iterar H x) (ult (iterar H x)) :=
    ⟨0,Nat.le_refl _,SelectorFinal.hoja p⟩
  rcases sinHueco p (prefijo p 0) ((exacto p).mpr ⟨q,u⟩) b (positivoUlt p)
    (SelectorFinal.hoja p).2 (extremo g e) with ⟨i,r,v⟩|⟨_,_,f,⟨i,a⟩,w⟩
  · rw [show i=0 by omega] at v
    exact v
  exact False.elim (h (EntreExtremos.ciclica ⟨H+i,by rw [sumar]; exact a⟩ f w))

theorem futura (g : 0<x) (h : ¬Ciclica x) (p : Fuente n s)
    (e : iterar (H+(i+2)) x=Z n) :
    Hojas H x s ↔ Hoja (iterar H x) s := by
  rw [sumar] at e
  exact ⟨fun q => (corte g h).mpr ⟨q,(preciso p).mpr ⟨_,e⟩⟩,fun q => ⟨H,Nat.le_refl _,q⟩⟩

theorem siguiente (g : 0<x) (h : ¬Ciclica x) (p : Fuente n s) :
    (Hojas H x s ∧ ∃ i, iterar (H+(i+3)) x=Z n) ↔
      Hoja (iterar H x) s ∧ ¬Previa n (iterar H x) := by
  constructor
  · rintro ⟨q,i,e⟩
    refine ⟨(futura g h p (i:=i+1) e).mp q,?_⟩
    intro v
    have a : iterar (H+2) x=Z n := by rw [sumar]; exact dos.mp v
    have c : Periodico (Z n) := by
      refine ⟨i,?_⟩
      rw [← a,← sumar,show H+2+(i+1)=H+(i+3) by omega,e,a]
    exact h (EntreExtremos.ciclica ((preciso p).mpr ⟨H,a⟩) p c)
  rintro ⟨u,v⟩
  obtain ⟨i,w⟩ := VisitaFuente.hoja p u
  cases i with
  | zero => exact False.elim (v w)
  | succ i =>
    refine ⟨⟨H,Nat.le_refl _,u⟩,i,?_⟩
    rw [sumar,sumar (i+1) 2]
    exact dos.mp w

end LecturaCorte
#print axioms LecturaCorte.corte
#print axioms LecturaCorte.futura
#print axioms LecturaCorte.siguiente
