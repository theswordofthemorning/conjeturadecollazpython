import CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna

/- Codex B · R1935 · Avocetas. Descartar las distancias deja toda una progresión sin reuniones en el rectángulo de los dos relojes. El primer término desde el que se aplica sólo necesita superar el borde del reloj rival. -/
namespace CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura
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
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (inversas encadena domina paralelas)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (propia inversa_final prolonga iguala)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (cerrada)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (fijo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis (tardio todos elimina)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (ambos fuerza rectangulo limpio)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (congruentes)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos paso junta_ambas desplaza divide clase)

theorem arbitraria (D L B : ℕ) : ∃n,B<n ∧ Dos D L n := by
  obtain ⟨x,_,h⟩ := junta_ambas D L
  have a : 0<paso D L := by unfold paso;positivity
  exact ⟨_,by have := Nat.le_mul_of_pos_left (B+1) a;omega,desplaza h (B+1)⟩

theorem vacia (p : ¬Escapa H) (D : ℕ) :
    ∃r<paso D (H+1),∀q,borde H<r+paso D (H+1)*q → ¬Dentro (r+paso D (H+1)*q) D H := by
  obtain ⟨r,t,h⟩ := junta_ambas D (H+1)
  exact ⟨r,t,fun q=>rectangulo p (desplaza h q).1 (desplaza h q).2⟩

theorem entera (p : CodexBAvocetasTreintaYDosMillonesDePasosDelRival.conjunto) (D : ℕ) :
    ∃r<paso D 32000012,∀q,borde 32000011<r+paso D 32000012*q →
      ¬Dentro (r+paso D 32000012*q) D 32000011 :=
  vacia (limpio p (by decide) (by decide)) D

end CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura
#print axioms CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura.arbitraria
#print axioms CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura.vacia
#print axioms CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura.entera
