import CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias

/- Codex B · R1894 · Avocetas. La primera llegada por pendiente en la rama inversa existe exactamente cuando algún prefijo mínimo admite un rival con reloj estrictamente menor. -/
namespace CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras limite)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa inferior compatible)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite multiplo)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa (baja sube incompatibles resultado)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro (gana)
open CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada (registros)
open CodexBAvocetasUnPlazoUniformeSiFallaElCertificado (plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Exactos Plazos SinAtajo ConAtajo bifurca alternativas consecuencia)
open CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord (nuevo mayor arrastra propaga)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (misma_lectura guias adelanta al_menos antes)

theorem arriba (h : Ras d n) (a : d>0) (t : Busca n d K) :
    Busca (iterar d n) 0 K := by
  obtain ⟨k,b,x,v⟩ := t
  have r := inferior (show Opcion n d k x from v)
  have z : 2^k<3^peso k x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^d)
    rw [mul_comm (2^d) (3^peso k x)] at r
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (mayor a h) (by positivity)) r
  exact ⟨k,b,x,by simpa only [iterar] using v.1,Or.inl (by simpa only [peso,pow_zero,mul_one,one_mul] using z)⟩

theorem replica (t : adelanta) : ConAtajo := by
  obtain ⟨n,d,k,h,_,l,z⟩ := antes t
  obtain ⟨D,p,u⟩ := nuevo d
  obtain ⟨m,_,v⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe D
  have w := propaga ((guias h v p.le (by omega)).mp z) (D-d)
  rw [Nat.add_sub_of_le p.le] at w
  have e : Extremo (D-1) (iterar D m) := extremo (by omega) u (fun i _=>v _ (by omega))
  have b := arriba v (by omega) w
  obtain ⟨j,a,q⟩ := b
  have g : Busca (iterar D m) 0 (D-2) := ⟨j,by omega,q⟩
  have r : Extremo (D-2+1) (iterar D m) := by rw [show D-2+1=D-1 by omega];exact e
  exact ⟨D-2,(divide _).resolve_left fun f=>f _ r g⟩

theorem ocasion (t : Atajo H) : adelanta := by
  obtain ⟨d,p,u⟩ := nuevo (H+1)
  obtain ⟨n,_,v⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe d
  have r : Record (H+1) d := fun i a l=>u i a (by omega)
  obtain ⟨k,b,x,e,w⟩ := gana t p.le r (show Guia (H+1) d n from fun i _=>v _ (by omega))
  exact ⟨n,d,k,v,by omega,x,e,Or.inl w⟩

theorem equivalente : ConAtajo ↔ adelanta :=
  ⟨fun ⟨_,t⟩=>ocasion t,replica⟩

end CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia
#print axioms CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia.arriba
#print axioms CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia.replica
#print axioms CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia.ocasion
#print axioms CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia.equivalente
