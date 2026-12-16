/- Con el plazo del Zorro todo regreso une el origen con su destino
   si éste está admitido, incluso antes de la llegada efectiva. -/
import UmbralTotal
import RedFibraTotal
namespace PasoInterior
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales RetornoElegido
open ComponenteTerminal MaximoFibra EscalaTotal RedHuellas

variable {l j h H t s i : Nat}

theorem centro (j : Nat) : Ruta (9*j+2) (6*j+1) :=
  uno (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))

theorem comun (w : Admite (2^(h+1)) (9*l+2)) (v : Primero l j t)
    (m : 13≤h) (k : 6*h/5≤H) :
    ∃ s, Hojas H (9*l+2) s ∧ Hoja (9*j+2) s := by
  obtain ⟨r,b,a,p,g,z⟩ := RegresoTotal.caracterizacion.mp ⟨_,v⟩
  obtain ⟨s,q⟩ := hay (by omega : 0<6*j+1)
  refine ⟨s,(lectura g z).mpr (crece (UmbralTotal.nivel w g z m k) ?_),unir (centro j) q.1,q.2⟩
  exact (show Hoja (8*j+1) s from ⟨unir (DosPasosRegreso.vecino j) q.1,q.2⟩)

theorem enlace (w : Admite (2^(h+1)) (9*l+2)) (v : Primero l j t)
    (m : 13≤h) (k : 6*h/5≤H) (q : Admite (2^(h+1)) (9*j+2)) :
    Red (2^(h+1)) H (9*l+2) (9*j+2) := by
  obtain ⟨s,u,z⟩ := comun w v m k
  obtain ⟨_,d,a⟩ := w
  obtain ⟨_,f,b⟩ := q
  exact .unir (.hoja d a u) (.vuelta (.hoja f b ⟨0,Nat.zero_le _,z⟩))

theorem extremos (v : Primero l j t) (p : Hoja (8*j+1) s) :
    Hoja (9*l+2) s ∨ Hoja (9*j+2) s := by
  by_cases d : j=0
  · subst j; exact Or.inr ⟨unir (centro 0) p.1,p.2⟩
  have b : Baja (8*j+1) (6*j+1) := Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  obtain ⟨x,u,y⟩ := abrir b p
  rcases u with a|a|a|⟨_,_,_,F,f,g⟩
  · omega
  · rw [show x=6*j+1 by omega] at y
    exact Or.inr ⟨unir (centro j) y.1,y.2⟩
  · have z : Nivel j 0 s := by
      rw [show x=16*(j/3)+11 by omega] at y
      exact (show j%3=2 ∧ FuenteTerminal.Fuente (j/3) s from ⟨by omega,y⟩)
    obtain ⟨k,h⟩ := EscalaTotal.existe v 0
    exact Or.inl ((AntesTotal.cero _).mp ((h s).mpr (crece (Nat.zero_le k) z)))
  have r : FinImpar (8*j+1) (12*j+3) := ⟨1,4*j+1,by omega,by omega,by omega⟩
  have := TerminalesHuella.unico r f
  omega

theorem hasta (v : Primero l j t) (u : i≤t) (p : Hoja (iterar i (9*l+2)) s) :
    Hoja (9*l+2) s ∨ Hoja (9*j+2) s :=
  ((ReinicioTotal.regreso v).mp ⟨i,u,p⟩).elim (extremos v) Or.inr

end PasoInterior
#print axioms PasoInterior.comun
#print axioms PasoInterior.enlace
#print axioms PasoInterior.hasta
