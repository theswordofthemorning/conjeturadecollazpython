import CodexBNudoDeV

/- Codex B · Todas las intersecciones de dos trayectos de los padres
   hasta la fecha 16 de cada uno, incluidos los propios orígenes. -/
namespace CodexBEncuentroDieciseis
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBPadresCadena CodexBNudoDeV
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z d i j k : ℕ}

def viajero (x : ℕ) := x%589824 ∈ QuinceMenos.pendientes
def tocan (x y : ℕ) := viajero x ∧ viajero y ∧
  ∃ i≤16, ∃ j≤16, iterar i x = iterar j y
def baja (x y : ℕ) := y<x ∧ tocan x y
def misma := Relation.EqvGen tocan
def minima (x : ℕ) := ∀ y, misma x y → x≤y
def final (x : ℕ) := ∀ y, ¬baja x y

theorem en (p : viajero x) : En (x%589824) x := ⟨p,rfl⟩

theorem grande (p : viajero x) : 27≤x :=
  (regla p (le_refl 16) rfl).grande

theorem intercambia (a : tocan x y) : tocan y x := by
  obtain ⟨p,q,i,h,j,l,e⟩ := a
  exact ⟨q,p,j,l,i,h,e.symm⟩

theorem unica (p : viajero x) (q : viajero y)
    (e : iterar 16 x = iterar 16 y) : x=y := inyectiva (en p) (en q) e.symm

theorem distancia (p : viajero x) (q : viajero y) (l : y<x) (g : i≤16)
    (e : iterar i x = iterar j y) : i+6≤j ∧ peso i x+4≤peso j y := by
  have r := (regla p g rfl).rango
  have a := grande q
  have b := ((universal p g rfl).1 y j ⟨by omega,l,e.symm⟩).2.1
  rw [CodexBDosPares.pares,CodexBDosPares.pares] at b
  have c := CodexBCuatroImpares.todas p g l e.symm
  omega

theorem continua (e : iterar i x = iterar j y) (d : ℕ) :
    iterar (i+d) x = iterar (j+d) y := by rw [sumar,sumar,e]

theorem ventana : baja x y ↔ y<x ∧ viajero x ∧ viajero y ∧
    ∃ j≤10, iterar j x = iterar 16 y := by
  constructor
  · rintro ⟨l,p,q,i,u,d,h,e⟩
    have v := (distancia p q l u e).1
    refine ⟨l,p,q,i+(16-d),by omega,?_⟩
    simpa only [Nat.add_sub_of_le h] using continua e (16-d)
  rintro ⟨l,p,q,j,u,e⟩
  exact ⟨l,p,q,j,by omega,16,le_rfl,e⟩

theorem toca_antes (p : viajero x) (q : viajero y) (d : j≤16)
    (e : iterar 16 x = iterar j y) : x≤y := by
  by_contra! l
  have := (distancia p q l le_rfl e).1
  omega

theorem limite (p : viajero x) (q : viajero y) (l : y<x) (u : i≤10)
    (e : iterar i x = iterar 16 y) : peso i x+4≤peso 16 y :=
  (distancia p q l (by omega) e).2

theorem cierto (m : minima x) : final x := by
  intro y a
  exact (m y (.rel _ _ a.2)).not_gt a.1

end CodexBEncuentroDieciseis
#print axioms CodexBEncuentroDieciseis.ventana
#print axioms CodexBEncuentroDieciseis.limite
#print axioms CodexBEncuentroDieciseis.toca_antes
