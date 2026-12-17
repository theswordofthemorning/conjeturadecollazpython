/- La hora límite incluye el último punto y descuenta las esperas.
   El lado izquierdo se define sin suponer llegada previa a 1. -/
import PrimeraHora
namespace PlazoUno
open Salidas Copa TerminalesHuella PesoFlechas PesoPrefijo ListaTerminales
open PrimeraHora
variable {x H i s j : Nat} {p q : Punto}

theorem construir (v : FinLista s j) (i : Nat) : Avance libre (s,i) (1,i+j) := by
  induction v generalizing i with
  | uno => exact .cero
  | @paso n s j f _ ih =>
    have k := ih (i+1+A (18*n+13))
    rw [← Nat.add_assoc i,← Nat.add_assoc i]
    exact .suma (.arco i trivial f) k

theorem quitar (w : Avance libre p q) (v : FinLista q.1 j) :
    ∃ d, FinLista p.1 d ∧ p.2+d≤q.2+j := by
  induction w generalizing j with
  | cero => exact ⟨_,v,Nat.le_refl _⟩
  | uno => exact ⟨_,v,Nat.add_le_add_right (Nat.le_succ _) _⟩
  | arco i u f =>
    refine ⟨_,.paso f v,?_⟩
    simp only [I]
    omega
  | suma _ _ ih ij =>
    obtain ⟨_,k,e⟩ := ij v
    obtain ⟨_,l,b⟩ := ih k
    exact ⟨_,l,Nat.le_trans b e⟩

theorem llega (g : 0<x) : Hojas H x 1 ↔
    ∃ i, Hora x i ∧ i≤pares x H+B (iterar H x) := by
  rw [ListaTerminales.hojas g]
  constructor
  · rintro ⟨j,u,r⟩
    obtain ⟨d,k,h⟩ := quitar u (j:=0) FinLista.uno
    simp only [inicio,I,Nat.zero_add,Nat.add_zero] at h
    exact ⟨_,⟨d,k,rfl⟩,Nat.le_trans h r⟩
  rintro ⟨_,⟨j,k,rfl⟩,h⟩
  have a := construir k (A x)
  unfold inicio I
  rw [Nat.zero_add]
  exact ⟨_,a,h⟩

theorem exacto (g : Alto x) : Hojas H x 1 ↔
    Llega x ∧ ParesTerminales.E x≤pares x H+B (iterar H x)+2 := by
  rw [llega (show 0<x by have := g.1; omega)]
  constructor
  · rintro ⟨i,t,r⟩
    obtain ⟨h,k⟩ := (exacta g i).mp t
    exact ⟨h,by omega⟩
  rintro ⟨h,y⟩
  have v := (SalidaExacta.reduccion PrioridadR.selector
    (show 0<x by have := g.1; omega)).mp h
  obtain ⟨j,w⟩ := medir v
  have t : Hora x (A x+j) := ⟨_,w,rfl⟩
  have := ((exacta g _).mp t).2
  exact ⟨_,t,by omega⟩

end PlazoUno
#print axioms PlazoUno.construir
#print axioms PlazoUno.quitar
#print axioms PlazoUno.llega
#print axioms PlazoUno.exacto
