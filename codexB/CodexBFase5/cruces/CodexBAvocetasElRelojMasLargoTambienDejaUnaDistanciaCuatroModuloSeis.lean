import CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta

/- Codex B · R1932 · Avocetas. Ante una guía con la rama inversa a su espalda, el primer rival deja un perfil de largo exactamente su reloj menos uno, aun cuando llegue con más pasos que el origen. -/
namespace CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis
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

theorem tardio (h : Ras d n) (e : Extremo (L+2) n)
    (m : Inicial n d (L+d+1) x) :
    ∃j,8*j≤3*(L+d) ∧ Caso j (L+d) := by
  have a := (tarde (s:=L+1) (d:=d) (x:=x) (n:=n)
    (by rw [show d+(L+1)=L+d+1 by omega];exact m)).1
  obtain ⟨z,c,b,w⟩ := recorte a e
  obtain ⟨p,u⟩ := prolonga w b h a
  have r := paralelas p u m (iguala m b w) (by rw [sumar,b])
  obtain ⟨j,v,f,q⟩ := distancia p r c (primero m).2
  exact ⟨j,q,f,_,z,p,v ▸ r⟩

theorem todos (h : Ras d n) (e : Extremo (H+1) n)
    (m : Inicial n d k x) (l : k≤H) :
    ∃A j,k=A+1 ∧ 8*j≤3*A ∧ Caso j A := by
  rcases le_or_gt k d with v|v
  · obtain ⟨A,j,t,_,a,b⟩ := extrae h m v
    exact ⟨A,j,t,a,b⟩
  let L := k-d-1
  have t : k=L+d+1 := by unfold L;omega
  rw [t] at m
  obtain ⟨j,a,b⟩ := tardio h (retrocede e (by omega)) m
  exact ⟨L+d,j,t,a,b⟩

theorem elimina (h : Ras d n) (e : Extremo (H+1) n) (r : Busca n d H) :
    Escapa H := by
  obtain ⟨k,l,x,m⟩ := existe_inicial r
  obtain ⟨A,j,v,a,b⟩ := todos h e m l
  exact ⟨A,j,by omega,a,b⟩

end CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis
#print axioms CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis.tardio
#print axioms CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis.todos
#print axioms CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis.elimina
