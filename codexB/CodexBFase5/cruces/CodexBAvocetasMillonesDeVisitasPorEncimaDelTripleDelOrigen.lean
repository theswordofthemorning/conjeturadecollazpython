import CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo

/- Codex B · R1999 · Avocetas. La suma de diferencias sólo cobra en las fechas donde el vecino tiene al menos un impar de ventaja. Cada una obliga a una visita estrictamente mayor que el triple del origen. -/
namespace CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen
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

def altas (n k x : ℕ) := ((range k).filter fun i=>3*n+1≤ iterar i x).card

theorem suma_altas (n k x : ℕ) :
    (altas n k x:ℚ)=∑i ∈ range k,if 3*n+1≤ iterar i x then (1:ℚ) else 0 := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem cantidad (w : Franja α L z) (p : Paralela L z (z+j))
    (b : ∀i≤L,n≤ iterar i z) : 8*j≤3*altas n L (z+j) := by
  have a : ∑i ∈ range L,(inversa i z-inversa i (z+j))≤(3:ℚ)/2*altas n L (z+j) := by
    rw [suma_altas,mul_sum]
    apply sum_le_sum
    intro i t
    have l := (mem_range.mp t).le
    split
    · have q := (w.2.2 i l).1.trans w.2.1.le
      linarith only [q,positiva i (z+j)]
    next g =>
      rcases (p.2.2 i l).eq_or_lt with v|v
      · rw [inversa,inversa,v];simp
      have r := CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.grande (H:=0) p l v
      have u := b i l
      norm_num at r
      omega
  rw [←diferencia p] at a
  push_cast at a
  have f : (8:ℚ)*j≤3*altas n L (z+j) := by linarith
  exact_mod_cast f

theorem desde_corte (t : L≤k) (n x : ℕ) : altas n L (ultimo k L x)≤altas n k x := by
  have b := sum_range_add (fun i=>if 3*n+1≤ iterar i x then (1:ℚ) else 0) (k-L) L
  rw [Nat.sub_add_cancel t,←suma_altas,←suma_altas] at b
  have a : (altas n k x:ℚ)=altas n (k-L) x+altas n L (ultimo k L x) := by
    rw [b,suma_altas n L]
    simp only [ultimo,sumar]
    rfl
  exact_mod_cast (show (altas n L (ultimo k L x):ℚ)≤altas n k x by
    rw [a];exact le_add_of_nonneg_left (by positivity))

theorem muchas (z : Alinea n d k x D y) (p : x<n) (b : Descartadas J) (l : J%6=4) :
    8*(J+6)≤3*altas n k x := by
  obtain ⟨L,j,v,t,_,q,⟨α,w⟩,g⟩ := corte z p
  rw [q] at g
  have a : J<j := lt_of_not_ge fun f=>b j f t ⟨L,t,α,_,w,g⟩
  have r : ∀i≤L,n≤ iterar i (ultimo D L y) := by
    intro i o
    have := z.1
    rw [ultimo,←sumar,show D-L+i=D-(L-i) by omega]
    exact z.2.2.2.2.1 _ (by omega : L-i≤k)
  have u := cantidad w g r
  have f := desde_corte v.le n x
  rw [q] at f
  omega

end CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen
#print axioms CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen.suma_altas
#print axioms CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen.cantidad
#print axioms CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen.desde_corte
#print axioms CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen.muchas
