import CodexBCopiasDeTodosLosPadres

/- Codex B · Dos filas del mapa de coordenadas son iguales exactamente
   cuando las trayectorias se reúnen con la misma fecha y el mismo peso.
   Un recorrido de etiqueta cero es un certificado de sustitución. -/
namespace CodexBIgualdadDeFilas
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBCartografia
open CodexBCoordenadasEn45 (completa)
open CodexBCopiasDeTodosLosPadres (lista replica mismo)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y z a e b h j P L w i k : ℕ} {u : Coordenadas}

def coincide (x y : ℕ) := ∃ i, iterar i x = iterar i y ∧ peso i x=peso i y
def mismaFila (x y : ℕ) := ∀ z, viajero z → ∀ u,
    mapa (ventana 45) x z u ↔ mapa (ventana 45) y z u

theorem cero : pista x y 0 ↔ coincide x y := by
  constructor
  · rintro ⟨i,k,f,h⟩
    have e := sub_eq_zero.mp h
    have t : i=k := by simpa [marca] using congrArg Prod.fst e
    subst k
    exact ⟨i,f,by simpa [marca] using congrArg Prod.snd e⟩
  rintro ⟨i,f,h⟩
  exact ⟨i,i,f,by rw [marca,marca,h,sub_self]⟩

theorem comun (t : coincide x y) (v : pista y z u) : pista x z u := by
  obtain ⟨_,_,p⟩ := cero.mpr t
  obtain ⟨_,_,q⟩ := v
  have h := triangula p q
  rw [zero_add] at h
  exact ⟨_,_,h⟩

theorem gira (t : coincide x y) : coincide y x := by
  obtain ⟨i,f,g⟩ := t
  exact ⟨i,f.symm,g.symm⟩

theorem sustituye (t : coincide x y) : pista x z u ↔ pista y z u :=
  ⟨comun (gira t),comun t⟩

theorem relacion : Equivalence coincide :=
  ⟨fun _=>⟨0,rfl,rfl⟩, fun e=>gira e,
    fun t r=>cero.mp (comun t (cero.mpr r))⟩

theorem exacta (p : viajero x) (q : viajero y) : mismaFila x y ↔ coincide x y := by
  constructor
  · intro e
    apply cero.mp
    exact (completa p q le_rfl).mp ((e y q 0).mpr ⟨0,.cero _⟩)
  intro t z r u
  rw [completa p r le_rfl,completa q r le_rfl]
  exact sustituye t

theorem todas (r : lista a b h j P L) (s : lista e b h j P L) (p : viajero w) :
    mismaFila (replica a b h j P L w) (replica e b h j P L w) := by
  apply (exacta (CodexBCopiasDeTodosLosPadres.todos r p).2.1
    (CodexBCopiasDeTodosLosPadres.todos s p).2.1).mpr
  exact cero.mp ⟨_,_,mismo r s p⟩

end CodexBIgualdadDeFilas
#print axioms CodexBIgualdadDeFilas.cero
#print axioms CodexBIgualdadDeFilas.comun
#print axioms CodexBIgualdadDeFilas.gira
#print axioms CodexBIgualdadDeFilas.sustituye
#print axioms CodexBIgualdadDeFilas.relacion
#print axioms CodexBIgualdadDeFilas.exacta
#print axioms CodexBIgualdadDeFilas.todas
