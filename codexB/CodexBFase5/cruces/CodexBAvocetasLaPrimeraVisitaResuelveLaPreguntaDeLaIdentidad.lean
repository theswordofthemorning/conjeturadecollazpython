import CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla

/- Codex B · R2128 · Avocetas. Para decidir la existencia de una
identidad afín sobre el borde basta la visita física al destino por
el primer socio. No hay que imponer pesos ni buscar otras visitas. -/
namespace CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito (criterio)
open CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos (dentro)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre precio conserva)
open CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla (vale)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (positivo)

variable {x D U K : ℕ}

def Rango (K U : ℕ) := 2^K<3^U ∧ 3^U<2^(K+1)

theorem exacta (a : borde (D+K)<x) (b : Rango K U) :
    Unica x D U ↔ ¬Libre x D (D+K) := by
  have c : modulo D U < 2^(D+K+1) := by
    rw [modulo,add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left b.2 (by positivity)
  constructor
  · intro g h
    obtain ⟨k,t,y,r,_,_,_,_,e,_⟩ := (criterio c).mp g
    exact h k t ⟨y,r,e⟩
  intro h
  unfold Libre at h
  push Not at h
  obtain ⟨k,l,e⟩ := h
  obtain ⟨i,v,f⟩ := precio a (Nat.le_add_right ..) l e
  have z : 2^i<2^D*3^U :=
    (Nat.pow_le_pow_right (by decide : 0<2) (v.trans l)).trans_lt
      (by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left b.1 (by positivity))
  obtain ⟨j,t,g⟩ := dentro f z
  exact vale a (Nat.le_add_right ..) (t.trans (v.trans l)) g

theorem repite (a : borde (D+K)<x) (b : Rango K U) (q : ℕ) :
    Unica (x+modulo D U*q) D U ↔ Unica x D U := by
  refine ⟨fun g=>(exacta a b).mpr ?_,fun g=>positivo g le_rfl le_rfl (dvd_mul_right _ _)⟩
  exact fun h=>(exacta (a.trans_le (Nat.le_add_right ..)) b).mp g (conserva a h b.1 q)

end CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad
#print axioms CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad.exacta
#print axioms CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad.repite
