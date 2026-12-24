import CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte

/- Codex B · R1885 · Avocetas. Si en la rama inversa canónica aparece un rival, vuelve para todos los largos posteriores. Mientras no aparezca, los períodos mínimos quedan fijados para todos los plazos propios. -/
namespace CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica cambia diferente)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala fase_mayor)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima)
open CodexBAvocetasElPrimerRivalDelPropioDestino (estricta real_cero)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (turno)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil posible Extremo existe)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (desde retrocede inversa preparados certificado)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (congruentes alcance misma_respuesta Dura Atajo divide)

theorem baja (p : Dura H) (l : K≤H) : Dura K := by
  obtain ⟨u,v⟩ := existe (H+1)
  intro x h a
  obtain ⟨k,b,t⟩ := (misma_respuesta h (retrocede v (by omega : K+1≤H+1))).mp a
  exact p u v ⟨k,b.trans l,t⟩

theorem sube (p : Atajo K) (l : K≤H) : Atajo H := by
  intro x h
  obtain ⟨k,b,t⟩ := p x (retrocede h (by omega : K+1≤H+1))
  exact ⟨k,b.trans l,t⟩

theorem incompatibles (p : Dura H) (t : Atajo H) : False := by
  obtain ⟨u,v⟩ := existe (H+1)
  exact p u v (t u v)

theorem certificado_todo (p : Dura H) (h : Extremo (H+1) y) : Base y H :=
  certificado h (Nat.le_succ _) (p y h)

theorem resultado (t : Dura H) (v : K≤H) :
    Comun D K p ↔ periodo D K∣p := by
  obtain ⟨_,h⟩ := existe (H+1)
  exact minimo_periodo (certificado_todo t h) v

end CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa
#print axioms CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.baja
#print axioms CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.sube
#print axioms CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.incompatibles
#print axioms CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.certificado_todo
#print axioms CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.resultado
