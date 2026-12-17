/- El testigo de h=13 persiste en toda una progresión. La bajada a
   un elegido menor usa una visita que no es el primer regreso. -/
import CambioAltura
import AnteriorImpar
namespace VisitaPosterior
open Salidas TerminalesHuella VecinasPrefijo RedHuellas InduccionImpares
open ComponenteTerminal IndiceTerminal CambioAltura

variable {b k L H x y i d : Nat}

theorem corto (a : Admite L y) (r : Red L H (origen (2*k+1)) y)
    (p : Ruta (iterar i y) b) (f : i≤H) (g : k<L) (u : b≤3*k) :
    Menor (2*k+1) L H := by
  have t := (cota (positivo (admitePos a) i) (Classical.choose_spec p)).1
  obtain ⟨s,q,z⟩ := hay t
  have w := AnteriorImpar.menor q t
  obtain ⟨j,jp⟩ := IndiceTerminal.existe (cota t (Classical.choose_spec q)).1 z
  have c : j≤k := by have := jp.2.2; omega
  have h : j=0 ∨ Clases j := by
    by_cases e : s=1
    · have := jp.2.2; exact Or.inl (by omega)
    have := jp.1
    exact Or.inr ((dominio _).mp ⟨s,by omega,jp⟩)
  refine ⟨codigo j,by unfold codigo; split <;> omega,
    (clasificacion _).mpr ⟨j,h,rfl⟩,?_⟩
  rw [valor]
  have e : Hojas H y s := ⟨i,f,unir p q,z⟩
  exact .unir (r.unir (fila a e)) (.vuelta (.hoja (by omega : j<L)
    (Or.inl rfl) ⟨0,Nat.zero_le _,IndiceTerminal.contiene jp⟩))

def inicial (q : Nat) := 8261+2^36*q
def visita (q : Nat) := 23525+3^6*2^28*q
def blanco (q : Nat) := 22635+54*3^20*q

theorem ocho (q : Nat) :
    iterar 8 (81*inicial q+20)=81*visita q+20 := by
  rw [show 81*inicial q+20=669161+2^8*(81*2^28*q) by unfold inicial; omega,
    TresUnos.trasladar,show iterar 8 669161=1905545 by decide +kernel,
    show TresUnos.peso 8 669161=6 by decide +kernel]
  unfold visita
  omega

theorem quince (q : Nat) :
    iterar 15 (81*visita q+20)=3433859+28563737812992*q := by
  rw [show 81*visita q+20=1905545+2^15*(81*3^6*2^13*q) by unfold visita; omega,
    TresUnos.trasladar,show iterar 15 1905545=3433859 by decide +kernel,
    show TresUnos.peso 15 1905545=10 by decide +kernel]
  omega

theorem ruta (q : Nat) : Ruta (iterar 15 (81*visita q+20)) (blanco q) := by
  rw [quince]
  unfold blanco
  refine unir (uno (b:=1716929+14281868906496*q) (Or.inr (Or.inr (Or.inr
    ⟨by omega,by omega,by omega,9*(858465+7140934453248*q),
      ⟨2,858465+7140934453248*q,by omega,by omega,rfl⟩,by omega⟩)))) ?_
  refine unir (uno (b:=1287697+10711401679872*q) (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))) ?_
  refine unir (uno (b:=965773+8033551259904*q) (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))) ?_
  refine unir (uno (b:=724330+6025163444928*q) (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))) ?_
  refine unir (uno (b:=362165+3012581722464*q) (Or.inl ⟨by omega,by omega⟩)) ?_
  refine unir (uno (b:=271624+2259436291848*q) (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))) ?_
  refine unir (uno (b:=135812+1129718145924*q) (Or.inl ⟨by omega,by omega⟩)) ?_
  refine unir (uno (b:=67906+564859072962*q) (Or.inl ⟨by omega,by omega⟩)) ?_
  refine unir (uno (b:=33953+282429536481*q) (Or.inl ⟨by omega,by omega⟩)) ?_
  exact uno (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))

theorem familia (q : Nat) (a : visita q<L) (h : 15≤H) :
    Elegido (2*inicial q+1) ∧ Menor (2*inicial q+1) L H := by
  have z : inicial q<L := by unfold visita at a; unfold inicial; omega
  have e : origen (2*inicial q+1)=81*inicial q+20 := by unfold origen; split <;> omega
  have g : 0<81*visita q+20 := by omega
  obtain ⟨s,w⟩ := hay g
  have r : Red L H (origen (2*inicial q+1)) (81*visita q+20) := by
    rw [e]
    exact .unir (.hoja z (Or.inr rfl) ⟨8,by omega,by rw [ocho];exact w⟩)
      (.vuelta (.hoja a (Or.inr rfl) ⟨0,Nat.zero_le _,w⟩))
  constructor
  · unfold Elegido inicial; dsimp; omega
  exact corto ⟨_,a,Or.inr rfl⟩ r (ruta q) h z (by unfold blanco inicial; omega)

end VisitaPosterior
#print axioms VisitaPosterior.corto
#print axioms VisitaPosterior.ocho
#print axioms VisitaPosterior.quince
#print axioms VisitaPosterior.ruta
#print axioms VisitaPosterior.familia
