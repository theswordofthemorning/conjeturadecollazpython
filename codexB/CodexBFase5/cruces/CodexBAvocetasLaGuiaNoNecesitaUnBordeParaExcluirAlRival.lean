import CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor

/- Codex B · R1919 · Avocetas. La ausencia de atajo equivale a la ausencia de encuentros reales desde un menor con reloj a lo sumo igual para toda guía, sin condición de altura ni de separación de potencias. -/
namespace CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad avance ultimo tramo valor cero uno siguiente orden)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (Supera separar obliga a_tiempo)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres otra gana recorta esencial)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa fase_mayor)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla suficiente)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)

open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)

theorem copia (d B : ℕ) : ∃n,B<n ∧ Ras d n := by
  obtain ⟨x,_,v⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe d
  have t : 0<2^d := by positivity
  refine ⟨x+2^d*(B+1),by have := Nat.le_mul_of_pos_left (B+1) t;omega,?_⟩
  have e : x+2^d*(B+1)≡x [MOD 2^d] := by simp [Nat.ModEq]
  exact fun i l=>(CodexBAvocetasUnaPalabraParaCadaListaDePesos.decide_pesos.mp e i l).trans (v _ l)

theorem sin_reunion (p : SinAtajo) (h : Ras d n) : ¬Realiza n d d :=
  fun t=>libre.mp p d n h (recorta (esencial h) le_rfl t)

theorem total : SinAtajo ↔ ∀d n,Ras d n → ¬Realiza n d d := by
  refine ⟨fun p _ _ h=>sin_reunion p h,fun h=>alternativas.mpr ?_⟩
  intro t
  obtain ⟨d,k,l,a⟩ := toda_copia t
  obtain ⟨n,b,v⟩ := copia d (borde d)
  obtain ⟨i,u,r⟩ := a n v b
  exact h d n v ⟨i,u.trans l.le,r⟩

theorem sin_tope (p : Dura (D-2)) (v : Record (D-1) D)
    (l : d≤D) (h : Ras d n) : ¬Realiza n d d :=
  fun t=>congela p v l h (recorta (esencial h) le_rfl t)

end CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival
#print axioms CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival.copia
#print axioms CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival.sin_reunion
#print axioms CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival.total
#print axioms CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival.sin_tope
