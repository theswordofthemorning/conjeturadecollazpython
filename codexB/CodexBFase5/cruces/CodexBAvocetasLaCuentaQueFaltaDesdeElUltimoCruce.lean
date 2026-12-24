import CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades

/- Codex B · R2023 · Avocetas. Lo que queda del saldo después del último cruce se mide con menos de dos inversos de la posición de cruce por cada paso restante. -/
namespace CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce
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

theorem queda (h : Paralela L n (n+j)) (l : i≤L) :
    4*(j:ℚ)-saldo i n (n+j)=
      ∑k ∈ range (L-i),(inversa (i+k) n-inversa (i+k) (n+j)) := by
  have g := diferencia h
  push_cast at g
  have q := sum_range_add (fun k=>inversa k n-inversa k (n+j)) i (L-i)
  rw [Nat.add_sub_of_le l] at q
  rw [saldo]
  linarith only [q,g]

theorem menos_de_dos (w : Franja α L n) (l : i<L) (p : iterar i n%2=1) :
    α<2*inversa i n := by
  have a := (CodexBAvocetasLaFaseNormalizadaSeParteEnDos.lee w l).mp p
  rw [relativa,div_lt_iff₀ (positiva ..)] at a
  exact a

theorem resto (w : Franja α L n) (h : Paralela L n (n+j))
    (l : i<L) (p : iterar i n%2=1) :
    4*(j:ℚ)-saldo i n (n+j)<2*(↑(L-i):ℚ)*inversa i n := by
  rw [queda h l.le]
  have a : (∑k ∈ range (L-i),(inversa (i+k) n-inversa (i+k) (n+j)))≤
      ∑_k ∈ range (L-i),α := by
    apply sum_le_sum
    intro k t
    have q := mem_range.mp t
    exact (sub_le_self _ (positiva ..).le).trans (w.2.2 _ (by omega)).1
  rw [sum_const,card_range,nsmul_eq_mul] at a
  exact a.trans_lt (by
    have q : 0<(↑(L-i):ℚ) := by exact_mod_cast Nat.sub_pos_of_lt l
    linarith only [mul_lt_mul_of_pos_left (menos_de_dos w l p) q])

end CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce
#print axioms CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce.queda
#print axioms CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce.menos_de_dos
#print axioms CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce.resto
