import CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho

/- Codex B · R2025 · Avocetas. El último cruce deja un tramo corto y un desplazamiento acotado. La reunión es la primera del tramo, el rival se queda por debajo del tope después de su primer paso y las visitas finales coinciden. -/
namespace CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota distintas)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango avanza)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone pesos)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio (saldo)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (factoriza identidad)
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (Techo antes)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz previo fin regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope (revisa conserva)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica faltan)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota hasta_seis)
open CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival (Sufijo)
open CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear (Alinea temprana ambos)
open CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival (corte)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (ultimo)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (positiva)
open CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro (un_paso baja)
open CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo (Cola lector ultimo_exceso)
open CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades (Corte baja_uno existe)
open CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce (queda menos_de_dos resto)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (identidad_distancia inferior superior)
open Reinicios (alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (decide_pesos)

def Salida (H r z y : ℕ) :=
  z%2=1 ∧ y%2=0 ∧ peso r z=peso r y+(H+1) ∧ iterar r z=iterar r y ∧
  (∀s≤r,peso s z≤peso s y+(H+1)) ∧ (∀s,0<s → s≤r → peso s y<peso s z) ∧
  ∀s<r,iterar s z≠iterar s y

def Marca (H F r D : ℕ) :=
  0<r ∧ r≤F ∧ 3^(H+1)≤2*D+1 ∧ 4*D+1<(2*r+1)*3^(H+1)

theorem ultima (h : Paralela L n x) (b : Rota L n x) (t : i<L) :
    iterar i n≠iterar i x := by
  intro a
  have e := h.2.1
  rw [←Nat.add_sub_of_le t.le,suma,suma,a] at e
  exact b i t (by omega) a

theorem cubre (w : Franja α L n) (h : Paralela L n (n+j))
    (b : Rota L n (n+j)) (u : Corte H F L n j i) :
    ∃D,Marca H F (L-i) D ∧ iterar i (n+j)=3^(H+1)*iterar i n+D ∧
      Salida H (L-i) (iterar i n) (iterar i (n+j)) := by
  obtain ⟨_,l,p,t,a,f,g⟩ := u
  have q : potencia i n (n+j)=3^(H+1) := by
    rw [potencia,t,Nat.add_sub_cancel_left]
  have m := inferior h l.le
  have y := superior w h l a
  have r := descompone h l.le
  rw [q] at m y r
  refine ⟨_,⟨by omega,by omega,m,y⟩,r,a,f,?_,?_,?_,?_,?_⟩
  · have z := h.2.1
    rw [←Nat.add_sub_of_le l.le,suma,suma] at z
    omega
  · rw [←sumar,←sumar,Nat.add_sub_of_le l.le,h.1]
  · intro s v
    have z := h.2.2 (i+s) (by omega)
    rw [suma,suma] at z
    omega
  · intro s c d
    have z := g (i+s) (by omega) (by omega)
    rw [suma,suma] at z
    omega
  intro s v
  rw [←sumar,←sumar]
  exact ultima h b (by omega)

end CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado
#print axioms CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado.ultima
#print axioms CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado.cubre
