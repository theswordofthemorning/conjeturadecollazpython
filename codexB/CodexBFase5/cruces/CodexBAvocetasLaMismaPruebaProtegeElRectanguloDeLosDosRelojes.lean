import CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis

/- Codex B · R1933 · Avocetas. Se excluyen todos los encuentros desde menores con plazo rival H y cualquier plazo propio a lo largo de la guía prolongada hacia atrás, si el origen supera el borde de H y no hay caso de distancia con ese reloj. -/
namespace CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes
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

theorem ambos (h : Ras d n) (e : Extremo (H+1) n)
    (v : borde H<n) (l : k≤H) (r : Cita n d k) : Escapa H := by
  apply elimina h e
  rcases le_or_gt H d with a|a
  · exact CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.recorta (esencial h) a ⟨k,l,r⟩
  exact (fijo (cerrada v le_rfl n le_rfl) a.le le_rfl (Or.inl (firme h))).mp ⟨k,l,r⟩

theorem fuerza (h : Ras D n) (e : Extremo (H+1) n) (v : borde H<n)
    (a : Dentro n D H) : Escapa H := by
  obtain ⟨d,t,k,l,r⟩ := a
  exact ambos (corta h t) e v l r

theorem rectangulo (p : ¬Escapa H) (h : Ras D n) (e : Extremo (H+1) n)
    (v : borde H<n) : ¬Dentro n D H :=
  fun r=>p (fuerza h e v r)

theorem limpio (p : Descartadas J) (a : J%6=4) (t : 3*(H-1)<8*(J+6)) :
    ¬Escapa H := by
  rintro ⟨L,j,l,b,w⟩
  exact CodexBAvocetasSinAcotarElLargoDeLaGuia.barrera p a t j w.1 (by omega) ⟨L,w⟩

end CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes
#print axioms CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.ambos
#print axioms CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.fuerza
#print axioms CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.rectangulo
#print axioms CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.limpio
