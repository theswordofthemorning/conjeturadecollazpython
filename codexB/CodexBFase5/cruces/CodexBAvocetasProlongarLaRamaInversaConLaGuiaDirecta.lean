import CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil

/- Codex B · R1931 · Avocetas. La rama inversa hasta n y la guía hacia delante desde n forman un solo perfil. Si el retraso es activo, tras los dos primeros pasos se conserva la franja correcta. -/
namespace CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta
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

theorem propia (h : Ras d n) (t : i≤d) : inversa i n=fase i := by
  rw [inversa,h i t]
  rfl

theorem inversa_final (w : ∀i≤L,peso i z=perfil L i) : inversa L z=escala L := by
  rw [inversa,iguala_pesos w]
  rfl

theorem prolonga (w : ∀i≤L,peso i z=perfil L i) (e : iterar L z=n)
    (h : Ras d n) (a : Activa (L+1)) :
    Franja (escala L) (L+d) z ∧ inversa (L+d) z=escala L*inversa d n := by
  have r := coincide w a
  refine ⟨⟨r.1,r.2.1,fun i u=>?_⟩,by rw [encadena,e,inversa_final w]⟩
  rcases le_total i L with b|b
  · exact r.2.2 i b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [encadena,e,inversa_final w,propia h (by omega)]
  have p := (show (0:ℚ)<1 by norm_num).trans_le r.1
  have v := rango k
  exact ⟨mul_le_of_le_one_right p.le v.2,by linarith only [mul_lt_mul_of_pos_left v.1 p]⟩

theorem iguala (m : Inicial n d (L+d+1) x) (e : iterar L z=n)
    (w : ∀i≤L,peso i z=perfil L i) : peso (L+d) z=peso (L+d) (T x) := by
  have v := tarde (s:=L+1) (d:=d) (x:=x) (n:=n)
    (by rw [show d+(L+1)=L+d+1 by omega];exact m)
  have p := v.2
  rw [preparados v.1,show d+(L+1)=L+d+1 by omega,peso,(primero m).1] at p
  rw [suma,e,iguala_pesos w]
  omega

end CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta
#print axioms CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.propia
#print axioms CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.inversa_final
#print axioms CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.prolonga
#print axioms CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.iguala
