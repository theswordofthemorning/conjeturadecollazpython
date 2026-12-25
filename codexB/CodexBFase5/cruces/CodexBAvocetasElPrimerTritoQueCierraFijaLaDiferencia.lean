import CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes

/- Codex B · R2151 · Avocetas. Cuando un hijo tiene regla y el
nodo anterior carece de ella en cualquier cola, el reloj máximo
permitido aumenta en dos. Todos los miembros altos del hijo tienen
el mismo retraso óptimo contra cualquier rival. -/
namespace CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (exacta)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre antes)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve (libre)
open CodexBAvocetasSepararUnCatalogoEnTresListas (sitio Alguna desplaza)
open CodexBAvocetasUnaPruebaFinitaParaCualquierCola (K rango cola)
open CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes (sitio_alto)

variable {x D U r t : ℕ}

theorem dos (u : 0<U) : K (U+1)≤K U+2 := by
  have h := (rango (show 0<U+1 by omega)).1
  have b : 2^K (U+1)<2^(K U+1+2) := by
    rw [pow_add (2:ℕ) (K U+1) 2]
    apply h.trans
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_le_of_lt (rango u).2.le (by decide) (by positivity)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  omega

def Optimo (x D k : ℕ) :=
  Cita x D (D+k) ∧ ∀d i,d≤D → i<d+k → ¬Cita x d i

theorem cierra (u : 0<U) (p : ¬Alguna x D U)
    (h : Alguna (sitio x D U r) D (U+1))
    (a : borde (D+K U+1)<sitio (sitio x D U r) D (U+1) t)
    (b : borde (D+K (U+1))<sitio (sitio x D U r) D (U+1) t) :
    K (U+1)=K U+2 ∧ Optimo (sitio (sitio x D U r) D (U+1) t) D (K U+2) := by
  have g := (cola (by omega : 0<U+1) b).mp h
  have q := (exacta b (rango (by omega : 0<U+1))).mp g
  have f := libre a (rango u) (by
    rw [desplaza]
    exact fun z=>p ⟨_,z⟩)
  unfold Libre at q
  push Not at q
  obtain ⟨k,l,e⟩ := q
  have w : D+K U+1<k := lt_of_not_ge fun j=>f k j e
  have := dos u
  refine ⟨by omega,?_,?_⟩
  · rwa [show D+(K U+2)=k by omega]
  intro d i m v
  exact antes (K:=K U+1) (by rw [←add_assoc];exact f) m (by omega)

theorem salto (u : 0<U) (p : ¬Alguna x D U)
    (h : Alguna (sitio x D U r) D (U+1)) : K (U+1)=K U+2 := by
  let t := borde (D+K U+1)+borde (D+K (U+1))+1
  exact (cierra u p h (t:=t) (sitio_alto _ _ _ (by unfold t;omega))
    (sitio_alto _ _ _ (by unfold t;omega))).1

end CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia
#print axioms CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia.dos
#print axioms CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia.cierra
#print axioms CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia.salto
