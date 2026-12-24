import CodexBAvocetasElPrimerRivalDelPropioDestino

/- Codex B · R1863 · Avocetas. Una preimagen de i pasos con el peso adecuado fabrica una llegada en i más uno al cambiar el siguiente trito del destino. -/
namespace CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Gana Mejor)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos mon)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima exacta)
open CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible (vuelta misma_fecha)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDelPropioDestino (positiva estricta menor relacion real_cero)

def Base (n H : ℕ) := ¬Busca n 0 H ∧ ∀i,i+1≤H → Activa (i+1) →
  ∃u,iterar i u=n ∧ minimo (i+1)=peso i u+1

theorem alterna (i : ℕ) : 2^i%3=1 ∨ 2^i%3=2 := by
  induction i with
  | zero => decide
  | succ i h => rw [pow_succ];omega

theorem abre (u i : ℕ) : ∃c,c≤2 ∧ (u+2^i*c)%3=2 := by
  have a := alterna i
  by_cases t : u%3=2
  · exact ⟨0,by decide,by omega⟩
  by_cases v : (u+2^i*1)%3=2
  · exact ⟨1,by decide,v⟩
  exact ⟨2,by decide,by omega⟩

theorem entra (a : y%3=2) : ∃x,x%2=1 ∧ T x=y := by
  refine ⟨(2*y-1)/3,by omega,?_⟩
  rw [T];split <;> omega

theorem trito (t : iterar i u=n) (p : minimo (i+1)=peso i u+1)
    (a : (u+2^i*c)%3=2) : Mejor (n+3^peso i u*c) 0 (i+1) := by
  obtain ⟨x,l,h⟩ := entra a
  refine ⟨x,?_,Or.inl ?_⟩
  · rw [iterar,iterar,h,(alzar ..).1,t]
  have b := (piso (i+1)).lt_of_ne (distinta i _)
  have e : peso (i+1) x=minimo (i+1) := by
    rw [peso,h,l,(alzar ..).2,p];omega
  rw [e,peso,pow_zero,mul_one,pow_zero,one_mul]
  exact b

end CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva
#print axioms CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.alterna
#print axioms CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.abre
#print axioms CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.entra
#print axioms CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.trito
