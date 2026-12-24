import CodexBAvocetasCincoPasosDesdeVeinte

/- Codex B · R1077 · Avocetas. Una entrada con un solo paso impar y llegada prescrita queda determinada por el lugar de ese paso. Para llegar a veinte, detrás de él hay un número par de pasos. -/
namespace CodexBAvocetasLaDireccionDeUnSoloImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)
open CodexBAvocetasElAdelantoDelSegundoPar (Visita extiende columnas)
open CodexBAvocetasCertificado (Cuatro)
open CodexBAvocetasRecortarLosCuatroRelojes (corta vuelve exacto)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)
open CodexBAvocetasLaFirmaDelSufijo (partes)
set_option maxHeartbeats 2600000
open CodexBAvocetasElCatalogoDelPlazoTemprano (igual)
open CodexBAvocetasLasVisitasDePesoUnoYDos (Opcion par)
open CodexBAvocetasSoloElRepartoCruzado (necesario)
open CodexBAvocetasCincoPasosDesdeVeinte (Veinte final basta desde)

theorem ecuacion (t i z : ℕ) : peso t i=1 ∧ iterar t i=z ↔
    ∃ r<t, 3*i+2^r=2^t*z := by
  induction t generalizing i with
  | zero => simp [peso]
  | succ t ih =>
    rw [peso,iterar,pow_succ',mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · have e : i=2*T i := by rw [T];simp [h];omega
      rw [h,zero_add,ih]
      constructor
      · rintro ⟨r,l,p⟩
        exact ⟨r+1,by omega,by rw [pow_succ'];omega⟩
      rintro ⟨_|r,l,p⟩
      · rw [pow_zero] at p
        omega
      rw [pow_succ'] at p
      exact ⟨r,by omega,by omega⟩
    have e : 3*i+1=2*T i := by rw [T];simp [h];omega
    rw [h]
    constructor
    · rintro ⟨f,g⟩
      have a := divide_todo (by omega : peso t (T i)=0)
      rw [g] at a
      exact ⟨0,by omega,by rw [pow_zero];omega⟩
    rintro ⟨_|r,l,p⟩
    · rw [pow_zero] at p
      rw [show T i=2^t*z by omega,(ceros ..).1,(ceros ..).2]
      exact ⟨rfl,rfl⟩
    rw [pow_succ'] at p
    omega

theorem resto (t : ℕ) : 2^t%3=1+t%2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ',Nat.mul_mod,ih]
    rcases Nat.mod_two_eq_zero_or_one t with e|e <;> rw [e] <;> norm_num <;> omega

theorem forma (g : Veinte t i) :
    ∃ r k, t=r+(2*k+1) ∧ 3*i+2^r=2^t*20 := by
  obtain ⟨r,l,e⟩ := (ecuacion ..).mp g
  have p := congrArg (fun x=>x%3) e
  change (3*i+2^r)%3=(2^t*20)%3 at p
  rw [Nat.add_mod,Nat.mul_mod (2^t),Nat.mul_mod_right,zero_add,resto,resto] at p
  refine ⟨r,(t-r-1)/2,?_,e⟩
  rcases Nat.mod_two_eq_zero_or_one t with b|b <;>
    rcases Nat.mod_two_eq_zero_or_one r with c|c <;> rw [b,c] at p <;> norm_num at p <;> omega

end CodexBAvocetasLaDireccionDeUnSoloImpar
#print axioms CodexBAvocetasLaDireccionDeUnSoloImpar.ecuacion
#print axioms CodexBAvocetasLaDireccionDeUnSoloImpar.resto
#print axioms CodexBAvocetasLaDireccionDeUnSoloImpar.forma
