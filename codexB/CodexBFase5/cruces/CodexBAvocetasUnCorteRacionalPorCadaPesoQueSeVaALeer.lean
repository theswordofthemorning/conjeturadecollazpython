import CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios

/- Codex B · R1775 · Avocetas. Se escribe la guía local con comparaciones de la fase inicial. -/
namespace CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial ultimo conjunto vuelve)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras existe siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina_coste)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto decide_pesos)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (subaditivo)
open CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra (peso_final paridad restaura)
open CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo (junta_coste escala partida)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas (necesita nivel suficiente minima entra cota admite)
open CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado (envolvente Ajusta faltan posible alcanza realiza_minimo mejor)
open CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso (puede separa anterior uno_menos)
open CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio (sube primero orden antes precio)
open CodexBAvocetasElMejorPrincipioParaCualquierFinal (cuenta terminal suma_igual optimo)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre coincide En Admisible cierra decide_final)
open CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia (basta viable limpio universal)
open CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal (guiaLocal coincide_final corte Precede tras_guia)
open CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal (tarifa desplaza aplica evaluacion)
open CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios (Opcion Lectura traduce)

def umbral (j : ℕ) : ℚ := 1/(3*fase j)
def guia (θ : ℚ) (j : ℕ) : ℕ := if θ≤umbral j then minimo j-1 else minimo j

theorem factor_tres (i : ℕ) : 3^minimo i<3*2^i := by
  have h := (rango i).1
  rw [fase,factor,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h
  exact_mod_cast h

theorem doble (i j : ℕ) :
    minimo (i+j)≤minimo i+minimo j ∧ minimo i+minimo j≤minimo (i+j)+1 := by
  refine ⟨subaditivo ..,?_⟩
  have b : 3^(minimo i+minimo j)<3^(minimo (i+j)+2) := by
    rw [pow_add,pow_add]
    calc
      _ < 3*2^i*(3*2^j) := Nat.mul_lt_mul_of_lt_of_lt (factor_tres i) (factor_tres j)
      _ = 2^(i+j)*3^2 := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (piso _)
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp b
  omega

theorem linea (i j : ℕ) :
    fase i≤umbral j ↔ minimo (i+j)+1≤minimo i+minimo j := by
  have p : 0<fase j := by linarith only [(rango j).1]
  rw [umbral,le_div_iff₀ (by positivity),show fase i*(3*fase j)=
    3*factor (i+j) (minimo i+minimo j) by rw [CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma];unfold fase;ring]
  rw [factor,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have t : 3*2^(i+j)≤3^(minimo i+minimo j) ↔ minimo (i+j)+1≤minimo i+minimo j := by
    have l := Nat.mul_le_mul_left 3 (piso (i+j))
    constructor
    · intro h
      by_contra! u
      have b : 3^(minimo i+minimo j)≤3^minimo (i+j) := Nat.pow_le_pow_right (by decide) (by omega)
      have a := factor_tres (i+j)
      omega
    intro h
    apply l.trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  exact_mod_cast t

theorem plantilla (i : ℕ) : guiaLocal i=guia (fase i) := by
  funext j
  have h := doble i j
  have a := monotono (by omega : i≤ i+j)
  rw [guiaLocal,guia]
  split
  next z => have t := (linea i j).mp z;omega
  next z => have t := mt (linea i j).mpr z;omega

end CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer
#print axioms CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.factor_tres
#print axioms CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.doble
#print axioms CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.linea
#print axioms CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.plantilla
