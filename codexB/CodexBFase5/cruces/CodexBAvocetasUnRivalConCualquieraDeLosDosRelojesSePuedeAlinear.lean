import CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada

/- Codex B · R1996 · Avocetas. Antes de usar un recuento se obtiene una trayectoria alineada con cada rival concreto. Si el rival tarda a lo sumo lo mismo no se exige el perfil inverso ni una altura mínima. -/
namespace CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear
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

def Alinea (n d k x D y : ℕ) :=
  k≤D ∧ (k<D ∨ y%2=1) ∧ iterar k x=iterar D y ∧
  (∃β,BandaLarga β D y) ∧ (∀i≤k,n≤ultimo D i y) ∧
  ∀i≤min k d,ultimo D i y=ultimo d i n

theorem temprana (h : Ras d n) (l : k≤d) (e : iterar k x=iterar d n)
    (t : x<n) : Alinea n d k x d n := by
  have p : 0<d := by
    by_contra! u
    rw [show k=0 by omega,show d=0 by omega,iterar,iterar] at e
    omega
  exact ⟨l,Or.inr (empieza h p),e,⟨1,guia h⟩,fun i _=>alta h (Nat.sub_le d i),
    fun _ _=>rfl⟩

theorem tardia (h : Ras d n) (l : d<k) (e : iterar k x=iterar d n)
    (t : k≤H) (a : borde H<n) (u : Extremo (H+1) n) :
    ∃y,Alinea n d k x (k+1) y := by
  let S := k-d+1
  have r : S+d=k+1 := by unfold S;omega
  have b : S≤H+1 := by omega
  obtain ⟨y,v,w⟩ := retrocede u b
  refine ⟨y,by omega,Or.inl (by omega),by rw [←r,sumar,v,e],⟨_,by rw [←r];exact doble h w v⟩,
    fun i g=>piso_doble a b v w h (by omega) (by omega),fun i g=>?_⟩
  rw [ultimo,ultimo,show k+1-i=S+(d-i) by omega,sumar,v]

theorem ambos (h : Ras d n) (e : iterar k x=iterar d n) (p : x<n)
    (t : k≤H) (a : borde H<n) (u : Extremo (H+1) n) :
    ∃D y,Alinea n d k x D y := by
  rcases le_or_gt k d with l|l
  · exact ⟨d,n,temprana h l e p⟩
  exact ⟨k+1,tardia h l e t a u⟩

end CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear
#print axioms CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear.temprana
#print axioms CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear.tardia
#print axioms CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear.ambos
