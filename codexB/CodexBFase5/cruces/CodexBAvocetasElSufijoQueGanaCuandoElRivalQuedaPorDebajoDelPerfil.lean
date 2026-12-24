import CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto

/- Codex B · R1930 · Avocetas. Si tras su primer paso el rival tiene el mismo peso final que un perfil alineado con el destino y el reloj propios, ningún peso parcial puede quedar por debajo del perfil. -/
namespace CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad ultimo tramo valor cero siguiente)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar Supera)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres esencial otra)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas sin_cita sin_busca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (preparados retrocede)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja coincide)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (separacion)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (primero)
open CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia (extrae)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
variable {α β : ℚ}

theorem inversas (v : inversa i x< inversa d n) : 2^i*3^peso d n<2^d*3^peso i x := by
  rw [inversa,inversa,div_lt_div_iff₀ (by positivity) (by positivity)] at v
  exact_mod_cast v

theorem encadena (i j n : ℕ) :
    inversa (i+j) n=inversa i n*inversa j (iterar i n) := by
  unfold inversa
  rw [suma,pow_add,pow_add]
  ring

theorem domina (h : Franja α A z) (a : inversa A z=α*inversa d n)
    (m : Inicial n d (A+1) x) (p : peso A z=peso A (T x)) (l : i≤A) :
    peso i z≤peso i (T x) := by
  by_contra! r
  have v : α< inversa i (T x) := (h.2.2 _ l).2.trans_le (separacion r)
  have u : inversa A z=inversa A (T x) := by rw [inversa,inversa,p]
  have t : inversa (A-i) (iterar i (T x))< inversa d n := by
    apply lt_of_mul_lt_mul_left _ (CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.positiva i (T x)).le
    rw [←encadena,Nat.add_sub_of_le l,←u,a]
    exact mul_lt_mul_of_pos_right v (CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.positiva ..)
  have e := m.1.1
  rw [iterar] at e
  exact m.2 (A-i) (by omega)
    ⟨iterar i (T x),by rw [←sumar,Nat.add_sub_of_le l,e],Or.inl (inversas t)⟩

theorem paralelas (h : Franja α A z) (a : inversa A z=α*inversa d n)
    (m : Inicial n d (A+1) x) (p : peso A z=peso A (T x)) (e : iterar A z=iterar d n) :
    Paralela A z (T x) := by
  have r := m.1.1
  rw [iterar] at r
  exact ⟨e.trans r.symm,p,fun _ l=>domina h a m p l⟩

end CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil
#print axioms CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil.inversas
#print axioms CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil.encadena
#print axioms CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil.domina
#print axioms CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil.paralelas
