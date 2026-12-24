import CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares

/- Codex B · R1992 · Avocetas. En los dos sufijos que siguen a la disparidad de bits coinciden los pesos y los destinos. La definición del primer cruce obliga a todas las desigualdades parciales. -/
namespace CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso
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

theorem final_de_cola (b : L≤d) (l : i≤L) :
    tramo L i (ultimo d L n)=tramo d i n := by
  rw [tramo,tramo,ultimo,ultimo,ultimo,←sumar,show d-L+(L-i)=d-i by omega]

theorem antes_del_cruce (b : L≤d) (l : i≤L) :
    tramo d L n=peso i (ultimo d L n)+tramo d (L-i) n := by
  have a := separar (n:=ultimo d L n) (Nat.sub_le L i)
  rw [Nat.sub_sub_self l,final_de_cola b (Nat.sub_le ..)] at a
  exact a

theorem ordenados (e : iterar k x=iterar d n) (l : k≤d) (h : Cruza d n k x L) :
    Paralela L (ultimo d L n) (ultimo k L x) := by
  have t := (cruza l h).1
  refine ⟨?_,t,fun i b=>?_⟩
  · rw [ultimo,ultimo,←sumar,←sumar,Nat.sub_add_cancel h.1.le,
      Nat.sub_add_cancel (h.1.le.trans l),e]
  have a := antes_del_cruce (n:=n) (h.1.le.trans l) b
  have q := antes_del_cruce (n:=x) h.1.le b
  have v := h.2.2 _ (Nat.sub_le L i)
  omega

end CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso
#print axioms CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso.final_de_cola
#print axioms CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso.antes_del_cruce
#print axioms CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso.ordenados
