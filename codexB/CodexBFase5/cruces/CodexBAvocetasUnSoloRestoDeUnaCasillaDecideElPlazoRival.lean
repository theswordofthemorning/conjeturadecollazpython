import CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres
import CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos

/- Codex B · R2084 · Avocetas. Para cada reloj rival basta comprobar las guías de una sola casilla, incluso tras imponer un resto coprimo con seis. -/
namespace CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos paso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro crece)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (fuerza)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto una atajo)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos ConAtajo)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (raiz)
open CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce (lista)
open CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto (Vuelve)
open CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion (Abre)
open CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos (pregunta_lista)
open CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres (inicio localizada)
open CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres (refina)

def Local (a s m z H : ℕ) : Prop :=
  ∃d B, ∀n,B<n → n≡z [MOD m] → (∃j,n=a+s*j) → Ras d n → Dentro n d H

variable {a D L m H : ℕ}

theorem restringe (t : Plazos H) (a s m z : ℕ) : Local a s m z H := by
  obtain ⟨d,M,h⟩ := una t
  exact ⟨d+M,1,fun n v _ _ g=>crece (h _ (by omega : M≤d+M) n v g) (by omega) le_rfl⟩

theorem recupera (ha : Dos D L a) (p : 0<m) (h : Nat.Coprime 6 m) (z H : ℕ) :
    Local a (paso D L) m z H ↔ Plazos H := by
  refine ⟨?_,fun t=>restringe t ..⟩
  rintro ⟨d,B,g⟩
  obtain ⟨n,l,u,c,j⟩ := refina ha d (H+1) z (max (borde H) B) p h
  have r := g n ((le_max_right ..).trans_lt l) c j u.1
  exact (exacto H).1.mpr (fuerza u.1 u.2 ((le_max_left ..).trans_lt l) r)

theorem ocho_mil (p : 0<m) (h : Nat.Coprime 6 m) (z : ℕ) :
    (∃H,Local inicio (paso 389 26) m z H) ↔
    ∃r i v u,(r,v)∈lista 6 131 0 raiz ∧ Vuelve v i u ∧ Abre u := by
  rw [←pregunta_lista,atajo]
  exact exists_congr (recupera localizada p h z)

end CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival
#print axioms CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival.restringe
#print axioms CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival.recupera
#print axioms CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival.ocho_mil
