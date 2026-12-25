import CodexBAvocetasElRelojProlongadoDivideLaPendiente

/- Codex B · R2101 · Avocetas. Una sola igualdad afín para la progresión entera equivale a una prueba finita. Hasta 187 tritos del índice bastan 688 pasos del socio. -/
namespace CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica Fija al_final topes paso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)

def Finita (x J U K : ℕ) :=
  ∃k≤K,∃y<x,∃c≤modulo J U, 0<y ∧ 0<c ∧ iterar k y=iterar J x ∧
    2^k*c≤modulo J U ∧ 3^peso k y*c=3^(peso J x+U)

variable {x J U K k y B b : ℕ}

theorem plazo (h : modulo J U<2^(K+1)) (g : Fija x J U k y B) : k≤K := by
  obtain ⟨c,p,e,_⟩ := paso g
  have q : 2^k≤B := e.symm ▸ Nat.le_mul_of_pos_right _ p
  by_contra! l
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) l).trans
    (q.trans (topes g).2.2.2))

theorem criterio (h : modulo J U<2^(K+1)) :
    Unica x J U ↔ Finita x J U K := by
  rw [al_final]
  constructor
  · rintro ⟨k,y,B,g⟩
    obtain ⟨p,l,a,r⟩ := topes g
    obtain ⟨c,z,e,q⟩ := paso g
    rw [e] at r
    exact ⟨k,plazo h g,y,l,c,(Nat.le_mul_of_pos_left _ (by positivity)).trans r,p,z,a,r,q⟩
  rintro ⟨k,_,y,l,c,_,p,_,a,r,q⟩
  refine ⟨k,y,2^k*c,fun t=>⟨by omega,Nat.add_lt_add_of_lt_of_le l
    (Nat.mul_le_mul_right t r),?_⟩⟩
  rw [modulo,Nat.mul_assoc (2^k),Nat.mul_assoc (2^J),(alzar ..).1,(alzar ..).1,
    a,← Nat.mul_assoc,← Nat.mul_assoc (3^peso J x),q,pow_add]

theorem uniforme (h : modulo J U<2^(K+1)) (e : Unica x J U) (t : ℕ) :
    Dentro (x+modulo J U*t) J K := by
  obtain ⟨k,y,B,g⟩ := al_final.mp e
  exact ⟨J,le_rfl,k,plazo h g,y+B*t,(g t).2.1,(g t).2.2⟩

theorem tamano (a : b≤187) : modulo 389 (2+b)<2^(688+1) := by
  calc
    _ ≤ 2^389*3^189 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ < _ := by decide +kernel

theorem casillas (a : b≤187) : Unica x 389 (2+b) ↔ Finita x 389 (2+b) 688 :=
  criterio (tamano a)

end CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito
#print axioms CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.plazo
#print axioms CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.criterio
#print axioms CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.uniforme
#print axioms CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.tamano
#print axioms CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.casillas
