import CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear

/- Codex B · R1997 · Avocetas. En el recorrido del rival concreto aparece la separación dictada por el barrido directo y más tarde la altura dictada por la lectura inversa. Todas las visitas desde el primer corte son al menos el origen. -/
namespace CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival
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

def Rastro (n d k x J E : ℕ) := ∃r i,0<r ∧ r< i ∧ i<k ∧
    8*(J+6)≤3*(k-r) ∧ n+(J+6)≤ iterar r x ∧
    3^(E+1)*n+(3^(E+1)-1)/2≤ iterar i x ∧
    (k-i≤d → 3^(E+1)*ultimo d (k-i) n+(3^(E+1)-1)/2≤ iterar i x) ∧
    ∀t,r≤t → t≤k → n≤ iterar t x

theorem corte (z : Alinea n d k x D y) (p : x<n) : ∃L j,Sufijo D y k x L j := by
  obtain ⟨l,a,e,⟨β,w⟩,b,_⟩ := z
  exact extrae w l a e (p.trans_le (b _ le_rfl))

theorem rastro (z : Alinea n d k x D y) (p : x<n) (b : Descartadas J) (l : J%6=4)
    (u : Unica E) : Rastro n d k x J E := by
  obtain ⟨L,j,v,t,h,q,⟨α,w⟩,g⟩ := corte z p
  rw [q] at g
  have a : J<j := lt_of_not_ge fun f=>b j f t ⟨L,t,α,_,w,g⟩
  obtain ⟨i,c,o,_,s⟩ := CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.visita u w (by omega) (by omega) g
  let r := k-L
  have e (m : ℕ) (f : m≤L) : iterar m (ultimo D L y)=ultimo D (L-m) y := by
    have := z.1
    rw [ultimo,←sumar,ultimo,show D-L+m=D-(L-m) by omega]
  have f (m : ℕ) : iterar m (ultimo D L y+j)=iterar (r+m) x := by rw [←q,ultimo,←sumar]
  have A := z.2.2.2.2.1
  have B := z.2.2.2.2.2
  have F := A L v.le
  have P : J+6≤j := by omega
  rw [e _ o.le,f] at s
  refine ⟨r,r+i,by unfold r;omega,by omega,by unfold r;omega,by unfold r;omega,?_,?_,?_,?_⟩
  · change n+(J+6)≤ultimo k L x
    omega
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (A (L-i) (by omega))) _).trans s
  · intro g
    have b : k-(r+i)=L-i := by unfold r;omega
    rwa [b,←B (L-i) (by omega)]
  intro t h₁ h₂
  have a := CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.grande g (show t-r≤L by unfold r;omega)
  rw [f,e _ (by unfold r;omega),Nat.add_sub_of_le h₁] at a
  exact (A (L-(t-r)) (by omega)).trans
    ((Nat.le_mul_of_pos_left _ (by unfold CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.potencia;positivity)).trans a)

end CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival
#print axioms CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival.corte
#print axioms CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival.rastro
