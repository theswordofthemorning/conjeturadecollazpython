import CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado

/- Codex B · R1994 · Avocetas. Cada rival que llega desde abajo contiene en su propio recorrido una pareja ordenada de la franja a distancia cuatro módulo seis. La alineación se conserva. -/
namespace CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival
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

theorem resto (w : BandaLarga β d n) (b : s<d) (a : 0<s)
    (p : iterar s n%2=0) : iterar (s+1) n%3=1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have t := cero_doble w (by omega : s+2≤d) p
  rw [visita,T,ite_eq_left p]
  rw [visita,T,ite_eq_right t] at p ⊢
  omega

theorem calcula (w : BandaLarga β d n) (l : k≤d) (h : Cruza d n k x L)
    (a : k<d ∨ n%2=1) :
    ∃α,Franja α L (ultimo d L n) ∧ ultimo d L n%3=1 ∧ ultimo k L x%3=2 := by
  obtain ⟨_,t,f⟩ := cruza l h
  let s := d-(L+1)
  have v := h.1
  have p : 0<s := by
    by_contra! y
    have q : d-(L+1)=0 := by unfold s at y;omega
    rw [ultimo,q,iterar] at t
    omega
  have u : s<d := by unfold s;omega
  have o : iterar s n%2=0 := t
  have r : ultimo d L n=iterar (s+1) n := by rw [ultimo];congr 1;unfold s;omega
  rw [r]
  refine ⟨_,tras_par w (by unfold s;omega) o,resto w u p o,?_⟩
  rw [←uno v,T,ite_eq_right (by omega : ultimo k (L+1) x%2≠0)]
  omega

def Sufijo (d n k x L j : ℕ) :=
  L<k ∧ j%6=4 ∧ 8*j≤3*L ∧ ultimo k L x=ultimo d L n+j ∧
  (∃α,Franja α L (ultimo d L n)) ∧ Paralela L (ultimo d L n) (ultimo k L x)

theorem extrae (w : BandaLarga β d n) (l : k≤d) (a : k<d ∨ n%2=1)
    (e : iterar k x=iterar d n) (p : x<ultimo d k n) : ∃L j,Sufijo d n k x L j := by
  obtain ⟨L,h⟩ := minimo_cruce e l p
  have t := ordenados e l h
  obtain ⟨α,r,b,c⟩ := calcula w l h a
  obtain ⟨j,v,q,g⟩ := distancia r t b c
  exact ⟨L,j,h.1,q,g,v,⟨α,r⟩,t⟩

end CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival
#print axioms CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival.resto
#print axioms CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival.calcula
#print axioms CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival.extrae
