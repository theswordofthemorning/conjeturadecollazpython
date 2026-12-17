/- Dos ejemplos finitos que alcanzan los máximos con H=0. -/
import AislarMinimo
namespace PisoMinimo
open Salidas VecinasPrefijo TerminalesHuella InduccionImpares
open SalidaTerminal (divide)

def izq (s : Nat) := s==2299 || s==2587
def der (s : Nat) := s==1659 || s==1867 || s==5899

set_option maxHeartbeats 4000000 in
theorem cercoIzq : solo izq 2299 11 384 766=true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem cercoDer : solo der 1659 8 110 219=true := by decide +kernel


theorem fija {a s : Nat} (g : 0<a) (p : a%16=11) (q : a%3≠2) :
    Hoja a s ↔ s=a := by
  have v : Terminal a := by
    apply (clase g).mpr
    have e : a=16*(a/16)+11 := by omega
    have y := FuenteTerminal.marca (a/16)
    rw [← e] at y
    exact .inr ⟨by omega,_,y,by omega⟩
  constructor
  · rintro ⟨⟨i,h⟩,_⟩
    cases h with
    | fin => rfl
    | paso w _ => exact False.elim (v _ w)
  rintro rfl
  exact ⟨mismo _,v⟩

theorem par {a b s : Nat} (e : a=2*b) (q : a%3≠2) : Hoja a s ↔ Hoja b s := by
  have w : Baja a b := .inl ⟨by omega,by omega⟩
  refine ⟨?_,FechasTerminales.paso w⟩
  intro h
  obtain ⟨c,p,t⟩ := FechasTerminales.abrir w h
  have : c=b := by rcases p with p|p|p|p <;> omega
  exact this ▸ t

theorem intermedia (s : Nat) : Hoja 6637 s ↔ Hoja 2489 s := by
  have d : Baja 6637 4978 := .inr (.inl ⟨by decide,by decide,by decide⟩)
  have c : Hoja 4978 s ↔ Hoja 2489 s := par rfl (by decide)
  refine ⟨?_,fun h => FechasTerminales.paso d (c.mpr h)⟩
  intro h
  obtain ⟨b,p,t⟩ := FechasTerminales.abrir d h
  have : b=4978 ∨ b=3318 := by rcases p with p|p|p|p <;> omega
  rcases this with rfl|rfl
  · exact c.mp t
  have a : Hoja 3318 s ↔ Hoja 1659 s := par rfl (by decide)
  exact FechasTerminales.paso (FuenteTerminal.ramaR 103) (a.mp t)

theorem dosExactas (s : Nat) : Hoja (origen 766) s ↔ s=2299 ∨ s=2587 := by
  refine (divide 143 s).trans ?_
  change (Hoja 2299 s ∨ Hoja 2587 s) ↔ _
  exact or_congr (fija (by decide) (by decide) (by decide))
    (fija (by decide) (by decide) (by decide))

theorem tresExactas (s : Nat) : Hoja (origen 219) s ↔ s=5899 ∨ s=1659 ∨ s=1867 := by
  refine (divide 368 s).trans ?_
  change (Hoja 5899 s ∨ Hoja 6637 s) ↔ _
  refine or_congr (fija (by decide) (by decide) (by decide))
    ((intermedia s).trans ((divide 103 s).trans ?_))
  change (Hoja 1659 s ∨ Hoja 1867 s) ↔ _
  exact or_congr (fija (by decide) (by decide) (by decide))
    (fija (by decide) (by decide) (by decide))

theorem minimoIzq : Elegido 766 ∧ ¬Menor 766 384 0 := by
  refine ⟨by unfold Elegido IndiceTerminal.Clases; decide,certificado (by decide) cercoIzq ?_⟩
  intro t h
  rcases (dosExactas t).mp h with rfl|rfl <;> decide

theorem minimoDer : Elegido 219 ∧ ¬Menor 219 110 0 := by
  refine ⟨by unfold Elegido IndiceTerminal.Clases; decide,certificado (by decide) cercoDer ?_⟩
  intro t h
  rcases (tresExactas t).mp h with rfl|rfl|rfl <;> decide

end PisoMinimo

#print axioms PisoMinimo.dosExactas
#print axioms PisoMinimo.tresExactas
#print axioms PisoMinimo.minimoIzq
#print axioms PisoMinimo.minimoDer
