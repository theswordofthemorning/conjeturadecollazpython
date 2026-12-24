import CodexBAvocetasSoloElRepartoCruzado

/- Codex B · R1076 · Avocetas. Hasta peso dos, la columna acierta al corte si y sólo si cinco pasos antes de terminar la rama cero vale veinte y ha gastado exactamente un impar. -/
namespace CodexBAvocetasCincoPasosDesdeVeinte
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

def Veinte (t i : ℕ) := peso t i=1 ∧ iterar t i=20

theorem final (g : Veinte t i) :
    peso (t+5) i=2 ∧ iterar (t+5) i=2 ∧
    (∀ p, iterar t (rama (t+5) i p)=20+96*p) := by
  rw [suma,sumar,g.1,g.2]
  refine ⟨by decide +kernel,by decide +kernel,fun p=>?_⟩
  rw [cuatro (by omega : t≤t+5),paso,g.1,g.2,Nat.add_sub_cancel_left]
  rfl

theorem basta (g : Veinte t i) : Juntas 1 (t+5) (numero 0 1 (t+5) i) := by
  have v := (final g).2.2
  rw [igual]
  refine ⟨⟨t,by omega,t+5,le_rfl,?_⟩,⟨t+2,by omega,t+5,le_rfl,?_⟩⟩
  · rw [sumar,v,v]
    decide +kernel
  rw [sumar,sumar,v,v]
  decide +kernel

theorem desde (h : 0 < i) (b : i<2^d) (l : peso d i≤2) (f : Temprana d i) :
    ∃ t, d=t+5 ∧ Veinte t i := by
  obtain ⟨k,a,g⟩ := (lectura ..).mp f
  obtain ⟨p,q,_,u,_⟩ := necesario h b l le_rfl a g
  have e := u.2.1
  have z := u.2.2
  rw [llega,p,q,rama,mul_zero,add_zero] at z
  have r : iterar (d-5) i=20 := z.symm
  refine ⟨d-5,by omega,?_,r⟩
  rw [show d=d-5+5 by omega,suma,r,show peso 5 20=1 by decide +kernel] at p
  omega

theorem exacto (h : 0 < i) (b : i<2^d) :
    peso d i≤2 ∧ Temprana d i ↔ ∃ t, d=t+5 ∧ Veinte t i := by
  constructor
  · exact fun ⟨l,g⟩=>desde h b l g
  rintro ⟨t,rfl,g⟩
  exact ⟨(final g).1.le,(lectura ..).mpr ⟨1,by decide,basta g⟩⟩

end CodexBAvocetasCincoPasosDesdeVeinte
#print axioms CodexBAvocetasCincoPasosDesdeVeinte.final
#print axioms CodexBAvocetasCincoPasosDesdeVeinte.basta
#print axioms CodexBAvocetasCincoPasosDesdeVeinte.desde
#print axioms CodexBAvocetasCincoPasosDesdeVeinte.exacto
