import CodexBAvocetasLasDistanciasQueNoVuelven

/- Codex B · R1120 · Avocetas. El término extra de cualquier palabra del atajo es a lo sumo un sexto de dos a la longitud por tres al peso. La constante es exacta a peso uno. -/
namespace CodexBAvocetasUnSextoDelFactor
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

theorem potencia (b : ℕ) : (6:ℤ)*(3^b-2^b)≤2^b*3^b := by
  rcases lt_or_ge b 3 with h|h
  · interval_cases b <;> decide
  have a : (6:ℤ)≤2^b :=
    le_trans (by decide : (6:ℤ)≤2^3) (pow_le_pow_right₀ (by decide) h)
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (by decide : (0:ℤ)≤6)) (mul_le_mul_of_nonneg_right a (by positivity))

theorem seis (a x : ℕ) : 6*extra a x≤2^a*3^peso a x := by
  let b := peso a x
  have l : b≤a := pocos a x
  have e : (2:ℤ)^a*iterar a x-3^b*x=extra a x := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast (adicion a x).1
  have v := CodexBAvocetasElIntervaloDeUnaPalabra.tope a x
  change (2:ℤ)^a*iterar a x-3^b*x≤2^(a-b)*3^b-2^a at v
  rw [e] at v
  have c : (2:ℤ)^a=2^(a-b)*2^b := by rw [←pow_add,Nat.sub_add_cancel l]
  have g : (6:ℤ)*extra a x≤2^a*3^b := by
    calc
      _ ≤ 6*(2^(a-b)*3^b-2^a) := mul_le_mul_of_nonneg_left v (by decide)
      _ = 2^(a-b)*(6*(3^b-2^b)) := by rw [c];ring
      _ ≤ 2^(a-b)*(2^b*3^b) := mul_le_mul_of_nonneg_left (potencia _) (by positivity)
      _ = _ := by rw [←mul_assoc,←c]
  exact_mod_cast g

theorem entero (t a m k p : ℕ) :
    6*resto t a m k p≤2^a*factor t a m k p := by
  unfold resto factor
  rw [mul_left_comm,mul_left_comm (2^a)]
  exact Nat.mul_le_mul_left _ (seis ..)

theorem exacto : 6*extra 1 1=2^1*3^peso 1 1 := by decide +kernel

end CodexBAvocetasUnSextoDelFactor
#print axioms CodexBAvocetasUnSextoDelFactor.potencia
#print axioms CodexBAvocetasUnSextoDelFactor.seis
#print axioms CodexBAvocetasUnSextoDelFactor.entero
#print axioms CodexBAvocetasUnSextoDelFactor.exacto
