import CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado

/- Codex B · R2026 · Avocetas. Para medir el tramo restante r basta con el resto binario de la guía en r bits. La diferencia de pesos prescrita compensa el factor en la ordenada del rival. -/
namespace CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario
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
open CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado (Salida Marca ultima cubre)

def rival (H D z : ℕ) := 3^(H+1)*z+D

theorem desplaza (H D z r u : ℕ) :
    rival H D (z+2^r*u)=rival H D z+2^r*(3^(H+1)*u) := by
  unfold rival
  ring

theorem traslada (v : z≡x [MOD 2^r]) (t : 0<r)
    (h : Salida H r z (rival H D z)) : Salida H r x (rival H D x) := by
  let y := rival H D z
  let w := rival H D x
  have b : y≡w [MOD 2^r] := (v.mul_left _).add_right _
  have a := decide_pesos.mp v
  have c := decide_pesos.mp b
  have eq (s n : ℕ) (d : peso s n=peso s (rival H D n)+(H+1)) :
      iterar s n=iterar s (rival H D n) ↔
      iterar s (n%2^s)=iterar s (rival H D (n%2^s)) := by
    generalize e : n%2^s=m
    have g : m+2^s*(n/2^s)=n := by rw [←e,Nat.mod_add_div]
    have u := alzar s m (n/2^s)
    have v' := alzar s (rival H D m) (3^(H+1)*(n/2^s))
    rw [g] at u
    rw [←desplaza,g] at v'
    rw [u.2,v'.2] at d
    rw [u.1,v'.1,d,pow_add,mul_assoc]
    omega
  have o : peso r x=peso r w+(H+1) := by
    rw [←a r le_rfl,←c r le_rfl]
    exact h.2.2.1
  have e := (eq r z h.2.2.1).mp h.2.2.2.1
  rw [show z%2^r=x%2^r from v] at e
  have meet := (eq r x o).mpr e
  have m := a 1 t
  have u := c 1 t
  rw [peso,peso,peso,peso] at m u
  have a₀ := h.1
  have a₁ : y%2=0 := h.2.1
  refine ⟨by omega,?_,o,meet,?_,?_,?_⟩
  · change w%2=0
    omega
  · intro s l
    change peso s x≤peso s w+(H+1)
    rw [←a s l,←c s l]
    exact h.2.2.2.2.1 s l
  · intro s g l
    change peso s w<peso s x
    rw [←a s l,←c s l]
    exact h.2.2.2.2.2.1 s g l
  intro s l h'
  have d := o
  rw [←Nat.add_sub_of_le l.le,suma,suma] at d
  change iterar s x=iterar s w at h'
  rw [h'] at d
  have f : peso s z=peso s y+(H+1) := by rw [a s l.le,c s l.le];omega
  have f₁ : peso s x=peso s w+(H+1) := by omega
  have o₁ := (eq s x f₁).mp h'
  have vm : z≡x [MOD 2^s] := v.of_dvd (Nat.pow_dvd_pow 2 l.le)
  rw [←show z%2^s=x%2^s from vm] at o₁
  exact h.2.2.2.2.2.2 s l ((eq s z f).mpr o₁)

theorem reduce (t : 0<r) :
    Salida H r z (rival H D z) ↔ Salida H r (z%2^r) (rival H D (z%2^r)) :=
  ⟨traslada (Nat.mod_modEq z (2^r)).symm t,traslada (Nat.mod_modEq z (2^r)) t⟩

end CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario
#print axioms CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario.desplaza
#print axioms CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario.traslada
#print axioms CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario.reduce
