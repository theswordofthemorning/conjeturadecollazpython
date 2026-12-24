import CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce

/- Codex B · R2024 · Avocetas. En la última caída de H más uno a H la altura del vecino es 3 elevado a H más uno veces la altura de la guía más un desplazamiento en una lista finita, aunque la distancia inicial y el largo sigan libres. -/
namespace CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho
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

theorem identidad_distancia (h : Paralela L n (n+j)) (l : i≤L) :
    4*(j:ℚ)-saldo i n (n+j)=
    (4*distancia i n (n+j)+1)*inversa i (n+j)-inversa i n := by
  have e := identidad i n (n+j)
  have p := congrArg (fun u : ℕ=>(u:ℚ)*inversa i (n+j)) (descompone h l)
  push_cast at e p
  have u := congrArg (fun z : ℚ=>(iterar i n:ℚ)*z) (factoriza (h.2.2 _ l))
  linarith only [e,p,u]

theorem inferior (h : Paralela L n (n+j)) (l : i≤L) :
    potencia i n (n+j)≤2*distancia i n (n+j)+1 := by
  have p := cubierto h l
  rw [mul_add,mul_one,←mul_assoc,mul_comm _ 2,mul_assoc] at p
  have v := descompone h l
  omega

theorem superior (w : Franja α L n) (h : Paralela L n (n+j))
    (l : i<L) (p : iterar i n%2=1) :
    4*distancia i n (n+j)+1<(2*(L-i)+1)*potencia i n (n+j) := by
  have a := resto w h l p
  rw [identidad_distancia h l.le,factoriza (h.2.2 _ l.le)] at a
  have t : 4*(distancia i n (n+j):ℚ)+1<
      (2*(↑(L-i):ℚ)+1)*potencia i n (n+j) := by
    apply lt_of_mul_lt_mul_right _ (positiva i (n+j)).le
    linarith only [a]
  exact_mod_cast t

end CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho
#print axioms CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho.identidad_distancia
#print axioms CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho.inferior
#print axioms CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho.superior
