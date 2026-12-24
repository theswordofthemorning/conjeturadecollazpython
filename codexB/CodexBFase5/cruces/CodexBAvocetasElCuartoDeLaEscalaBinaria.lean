import CodexBAvocetasUnSextoDelFactor

/- Codex B · R1121 · Avocetas. Con las dos reuniones la distancia reflejada multiplicada por cuatro no supera dos a la t. Para demostrarlo basta la pareja que incluye a la rama cero. -/
namespace CodexBAvocetasElCuartoDeLaEscalaBinaria
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasLasDosEscalasDelReflejo (escala pos tope sube techo cae suelo mitad)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista prefijo corte valor extra adicion)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
variable {A B D E F G J K Q R U V X : ℕ}
open CodexBAvocetasElPrecioDeUnRelojAnterior (separa grande gasto)
open CodexBAvocetasElPocoCrecimientoDeUnaVisita (coste umbral tiempo lento grande_umbral)
open CodexBAvocetasNingunRelojAntesDelCorte (Alta alta espacio previo)
open CodexBAvocetasTrasladarLasDosReuniones (cambia lee)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK cita acierto margen)
open CodexBAvocetasLasDosCifrasDelReloj (factor resto cabe completa salida cotas cruza)
open CodexBAvocetasUnRepresentantePorResiduo (igual)
open CodexBAvocetasLaDistanciaQuePermiteUnaCita (separa necesaria corta)
open CodexBAvocetasLaSegundaCoordenadaDeLaTabla (reuniones)
open CodexBAvocetasLasAlturasDePocoCrecimiento (bajas cuenta_bajas)
open Finset
open CodexBAvocetasLaTablaDelBordeDerecho (muestra tabla fila grande residuo finito equivale positivo errores estable)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta fase vuelve)
open CodexBAvocetasLaVueltaDeUnaDistancia (Vuelve avanza vuelta_pos restaura repite)
open CodexBAvocetasDosAciertosConUnaDistancia (Testigo Tantas marcas corto orden pocas todas)
open CodexBAvocetasCuantosAciertosObliganARepetir (criterio exitos limite por_cantidad)
open CodexBAvocetasLaPeriodicidadDeLaRespuesta (Periodica con_vuelta ninguna periodica)
open CodexBAvocetasUnPeriodoParaTodasLasDistancias (EnCiclo Comun origen multiplo finitos desde_ciclo universal)
open CodexBAvocetasLasDistanciasQueNoVuelven (Unica ordenada cantidad salvo ya_repite)
open CodexBAvocetasUnSextoDelFactor (seis entero)

theorem par (A : a≤t) (f : factor t a m k 0=B*2) : a<t := by
  by_contra! e
  have u : a=t := by omega
  subst a
  rw [factor,Nat.sub_self,pow_zero,one_mul,mul_comm B] at f
  have g := (dos_potencias (peso t (lista m k 0)) 1).symm
  have z := g.dvd_of_dvd_mul_left (show (2:ℕ)^1∣3^peso t (lista m k 0)*1 by
    rw [mul_one,f];exact dvd_mul_right ..)
  exact absurd z (by decide)

theorem cuatro (A : a≤t) (B : b≤t) (g : 3^t*(k+1)≤m) (l : 0<q)
    (e : iterar a (lista m k 0)=iterar b (lista m k q)) : 4*k≤2^t := by
  obtain ⟨v,u⟩ := (separa A B g 0 q).mp e
  rw [zero_add,mul_one] at v
  let D := factor t a m k 0
  let F := factor t b m k q
  have p : 0<D := (cotas A ..).1
  have z := entero t a m k 0
  change D=F*(q+1) at v
  change resto t a m k 0+F*k=resto t b m k q+D*k at u
  have r : 2^a*D≤2^t*D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) A)
  have j : 6*resto t a m k 0≤2^a*D := z
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_assoc,mul_comm k D]
  by_cases h : q=1
  · rw [h] at v
    have y := par A v
    have s : 2*(2^a*D)≤2^t*D := by
      rw [←mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) y)
    have l1 : D*k=2*(F*k) := by rw [v];ring
    omega
  have y : 3*(F*k)≤D*k := by
    rw [v,←mul_assoc,mul_comm 3 F]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega

theorem acierta_cerca (g : 3^t*(k+1)≤m) (f : acierta t (lista m k)=true) : 4*k≤2^t := by
  obtain ⟨j,_,⟨a,A,b,B,e⟩,_⟩ := (lectura ..).mp f
  exact cuatro A B g (Nat.succ_pos j) e

theorem filtro (f : fila t d k=true) : 4*retro d k≤2^t := by
  simp only [fila,tabla,Bool.and_eq_true] at f
  exact acierta_cerca (CodexBAvocetasLaTablaDelBordeDerecho.grande t (retro d k)
    (escala d k%2^t)) f.2

end CodexBAvocetasElCuartoDeLaEscalaBinaria
#print axioms CodexBAvocetasElCuartoDeLaEscalaBinaria.par
#print axioms CodexBAvocetasElCuartoDeLaEscalaBinaria.cuatro
#print axioms CodexBAvocetasElCuartoDeLaEscalaBinaria.acierta_cerca
#print axioms CodexBAvocetasElCuartoDeLaEscalaBinaria.filtro
