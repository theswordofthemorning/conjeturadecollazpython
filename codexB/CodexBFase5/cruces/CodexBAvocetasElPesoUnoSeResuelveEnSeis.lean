import CodexBAvocetasTransportarLosCuatroRelojes

/- Codex B · R1023 · Avocetas. Después de la firma de peso uno sólo quedan dos cuartetos. Los dos pasan con seis pasos adicionales y ninguno con cinco. -/
namespace CodexBAvocetasElPesoUnoSeResuelveEnSeis
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasDecision (tablero Cubre acierta lectura exacto)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (amplia)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u w x y z q m : ℕ} {v g : Cuatro}
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasCincoNivelesDeMargen (Imagen reproduce)
open CodexBAvocetasTransportarLosCuatroRelojes (columna normal llega mas aumenta conserva)

def baja (y : ℕ) : Cuatro := fun p=>y+3*p

theorem verifica (v : y=1 ∨ y=2) :
    acierta 6 (baja y)=true ∧ acierta 5 (baja y)=false := by
  rcases v with rfl|rfl <;> decide +kernel

theorem positivo (p : 0 < i) (d : ℕ) : 0 < iterar d i := by
  induction d generalizing i with
  | zero => rwa [iterar]
  | succ d ih =>
    rw [iterar]
    apply ih
    rw [T]
    split <;> omega

theorem ensaya (h : Firma d i 1 y) (p : 0 < i) :
    acierta (6+d) (columna d i)=true := by
  have z := limite h
  have v := positivo p d
  rw [h.valor] at v
  rw [pow_one] at z
  exact llega (m:=0) (verifica (y:=y) (by omega)).1 (fun r=>by
    rw [iterar,columna,(alzar ..).1,h.cuenta,h.valor,pow_one,baja])

theorem vecina (h : Firma d i w y) (b : 2≤w)
    (l : tablero 0 1 1 (d+6) q=true) :
    acierta (q+d) (columna d i)=true := by
  obtain ⟨j,p,t,a,e⟩ := reproduce h b
  obtain ⟨r,s,k,u,g⟩ := (exacto ..).mp l j p t
  rw [normal] at g
  have f : Imagen d i (j+r) := by
    interval_cases r
    · exact a
    exact e
  exact (lectura ..).mpr ⟨k,u,conserva (m:=d+6) f g⟩

end CodexBAvocetasElPesoUnoSeResuelveEnSeis
#print axioms CodexBAvocetasElPesoUnoSeResuelveEnSeis.verifica
#print axioms CodexBAvocetasElPesoUnoSeResuelveEnSeis.positivo
#print axioms CodexBAvocetasElPesoUnoSeResuelveEnSeis.ensaya
#print axioms CodexBAvocetasElPesoUnoSeResuelveEnSeis.vecina
