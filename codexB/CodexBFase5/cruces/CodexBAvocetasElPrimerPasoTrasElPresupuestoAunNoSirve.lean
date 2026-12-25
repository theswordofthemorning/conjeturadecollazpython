import CodexBAvocetasTreceVecinosParaDescartarElPrecio

/- Codex B · R2134 · Avocetas. Si la clase no tiene regla única,
también queda excluido un paso más del rival. Un peso excesivo
dejaría un sufijo prohibido. -/
namespace CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre precio)
open CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos (sufijo dentro)
open CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla (vale)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango)
open CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles (Cabe)

variable {x D U K i : ℕ}

theorem libre (a : borde (D+K+1)<x) (b : Rango K U) (h : ¬Unica x D U) :
    Libre x D (D+K+1) := by
  intro k t z
  have l : D≤D+K+1 := by omega
  obtain ⟨i,w,g⟩ := precio a l t z
  have f (j : ℕ) (q : j≤D+K) : 2^j<2^D*3^U :=
    (Nat.pow_le_pow_right (by decide : 0<2) q).trans_lt
      (by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left b.1 (by positivity))
  by_cases e : i≤D+K
  · obtain ⟨s,v,y⟩ := dentro g (f i e)
    exact h (vale a l (by omega) y)
  obtain ⟨y,u,r⟩ := g
  have p : peso D x+U<peso i y := by
    by_contra! m
    have j : 2^i*3^peso D x≤2^D*3^(peso D x+U) :=
      (show 2^i*3^peso D x≤2^D*3^peso i y from r.elim (fun v=>v.le) (fun v=>v.1.le)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) m))
    rw [show i=D+(K+1) by omega,pow_add (2:ℕ),pow_add (3:ℕ),mul_assoc,
        mul_comm (3^peso D x) (3^U)] at j
    exact b.2.not_ge (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left j (by positivity))
      (by positivity))
  have d1 : i=1+(i-1) := by omega
  have r₀ : peso i y=peso 1 y+peso (i-1) (iterar 1 y) := by
    rw [←Cota.sumaPeso,←d1]
  have r₁ : peso 1 y≤1 := CodexBAvocetasDosRazones.pocos ..
  obtain ⟨s,v,c,d,o⟩ := sufijo (show peso D x+U ≤ peso (i-1) (iterar 1 y) by omega)
  rw [←Salidas.sumar,←d1] at d
  have j : Cabe x D s U := by
    refine ⟨c,d.trans u,o.le,.inl ?_⟩
    rw [o,pow_add,mul_comm (3^peso D x) (3^U),←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (f s (by omega)) (by positivity)
  exact h (vale a l (by omega) j)

end CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve
#print axioms CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.libre
