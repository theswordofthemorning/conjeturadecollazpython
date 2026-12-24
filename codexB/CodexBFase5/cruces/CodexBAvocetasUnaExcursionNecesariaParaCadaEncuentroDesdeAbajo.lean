import CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival

/- Codex B · R1998 · Avocetas. El límite se aplica a cualquier encuentro temprano de cualquier guía. En la guía prolongada con altura suficiente se aplica a todos los encuentros con el reloj del rival dentro de su plazo. -/
namespace CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo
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

theorem hasta (h : Ras d n) (l : k≤d) (p : x<n) (e : iterar k x=iterar d n)
    (b : Descartadas J) (w : J%6=4) (u : Unica E) : Rastro n d k x J E :=
  rastro (temprana h l e p) p b w u

theorem despues (h : Ras d n) (t : k≤H) (a : borde H<n) (g : Extremo (H+1) n)
    (p : x<n) (e : iterar k x=iterar d n)
    (b : Descartadas J) (w : J%6=4) (u : Unica E) : Rastro n d k x J E := by
  obtain ⟨_,_,z⟩ := ambos h e p t a g
  exact rastro z p b w u

theorem real (h : Ras d n) (p : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃H,k≤H ∧ borde H<n ∧ Extremo (H+1) n)
    (b : Descartadas J) (w : J%6=4) (u : Unica E) : Rastro n d k x J E := by
  rcases a with l|⟨H,t,v,r⟩
  · exact hasta h l p e b w u
  exact despues h t v r p e b w u

end CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo
#print axioms CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo.hasta
#print axioms CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo.despues
#print axioms CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo.real
