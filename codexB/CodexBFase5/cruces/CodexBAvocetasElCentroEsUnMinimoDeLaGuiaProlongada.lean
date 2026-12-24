import CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival

/- Codex B · R1995 · Avocetas. Desde el centro la guía directa nunca baja del origen. En la rama inversa lo mismo vale para cada visitante anterior cuando el origen supera el borde del tramo hacia atrás. -/
namespace CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada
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

theorem alta (h : Ras d n) (l : i≤d) : n≤ iterar i n := by
  have z := avance i n
  rw [h i l] at z
  have b := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ (piso i)).trans z)
    (by positivity : 0<2^i)
  unfold dobla at b
  omega

theorem detras (a : borde H<n) (t : S≤H) (e : iterar S y=n)
    (w : ∀i≤S,peso i y=perfil S i) : n≤y := by
  induction S using Nat.strong_induction_on generalizing y with
  | h S ih =>
    cases S with
    | zero => rw [iterar] at e;exact e.ge
    | succ S =>
      by_contra! g
      have z : ∀j<S+1,0<j → n≤ iterar j y := by
        intro j b p
        have u := fun i (r : i≤S+1-j)=>desde w (Nat.sub_le (S+1) j) r
        rw [Nat.sub_sub_self b.le] at u
        exact ih (S+1-j) (by omega) (by omega) (by rw [←sumar,Nat.add_sub_of_le b.le,e]) u
      have q := CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.siempre a t g.le z
      have u := CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.firme a t q g.le e.ge
      rw [iguala_pesos w] at u
      exact distinta S _ (le_antisymm u (bajo _).1)

theorem piso_doble (a : borde H<n) (t : S≤H+1) (e : iterar S y=n)
    (w : ∀i≤S,peso i y=perfil S i) (h : Ras d n) (l : 0< i) (v : i≤S+d) :
    n≤ iterar i y := by
  rcases le_total i S with b|b
  · have u := fun j (r : j≤S-i)=>desde w (Nat.sub_le S i) r
    rw [Nat.sub_sub_self b] at u
    exact detras a (by omega : S-i≤H) (by rw [←sumar,Nat.add_sub_of_le b,e]) u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [sumar,e]
  exact alta h (by omega)

theorem empieza (h : Ras d n) (l : 0<d) : n%2=1 := by
  have a := h 1 l
  rw [peso,peso,show minimo 1=1 by decide +kernel] at a
  omega

end CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada
#print axioms CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada.alta
#print axioms CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada.detras
#print axioms CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada.piso_doble
#print axioms CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada.empieza
