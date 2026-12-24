import CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen

/- Codex B · R2000 · Avocetas. Sobre el mismo rival que parte de abajo, el núcleo exige 65547 visitas por encima del triple y al menos una por encima de 2187 veces el origen. Los recuentos externos elevan las dos cotas. -/
namespace CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala parte limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla tramo ultimo valor orden uno avance)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (cola)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (propia inversa_final)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (visita)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior perfil bajo Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFirmaDelSufijo (partes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares (Cruza alguno minimo_cruce cuenta cruza)
open CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso (final_de_cola antes_del_cruce ordenados)
open CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado (BandaLarga guia doble par cero_doble tras_par)
open CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival (resto calcula Sufijo extrae)
open CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada (alta detras piso_doble empieza)
open CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear (Alinea temprana tardia ambos)
open CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival (Rastro corte rastro)
open CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo (hasta despues real)
open Finset
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (cubierto potencia)
open CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen (altas suma_altas cantidad desde_corte muchas)

def Exige (n k x V F : ℕ) := V≤altas n k x ∧
    ∃i,0< i ∧ i<k ∧ F*n+(F-1)/2≤ iterar i x

theorem dos (h : Ras d n) (p : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃H,k≤H ∧ borde H<n ∧ Extremo (H+1) n)
    (b : Descartadas J) (w : J%6=4) (u : Unica E) :
    Exige n k x ((8*(J+6)+2)/3) (3^(E+1)) := by
  obtain ⟨r₀,i,l₀,o₀,t,_,_,g,_⟩ := real h p e a b w u
  have z : ∃D y,Alinea n d k x D y := by
    rcases a with l|⟨H,t,v,r⟩
    · exact ⟨d,n,temprana h l e p⟩
    exact ambos h e p t v r
  obtain ⟨_,_,r⟩ := z
  have f := muchas r p b w
  exact ⟨by omega,i,by omega,t,g⟩

theorem nucleo (h : Ras d n) (p : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃H,k≤H ∧ borde H<n ∧ Extremo (H+1) n) :
    Exige n k x 65547 2187 := dos h p e a CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lista (by decide) seis_cota

theorem contraste (h : Ras d n) (p : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃H,k≤H ∧ borde H<n ∧ Extremo (H+1) n)
    (b : conjunto) (u : Unica 11) :
    Exige n k x 32000011 531441 := dos h p e a b (by decide) u

end CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta
#print axioms CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.dos
#print axioms CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.nucleo
#print axioms CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.contraste
