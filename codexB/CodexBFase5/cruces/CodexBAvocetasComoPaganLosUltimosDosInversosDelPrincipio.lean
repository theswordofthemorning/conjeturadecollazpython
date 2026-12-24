import CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso

/- Codex B · R1768 · Avocetas. El efecto del corte se puede comparar aun si el sufijo empieza en par. -/
namespace CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio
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

theorem sube (j y : ℕ) : coste j y≤coste (j+1) y := by
  rw [coste,coste,extra,partes]
  rcases Nat.mod_two_eq_zero_or_one (iterar j y) with z|z
  · rw [z,ite_eq_left rfl,add_zero]
  rw [z,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ]
  push_cast
  field_simp
  linarith [show (0:ℚ)≤2^j from by positivity]

theorem primero (p : y%2=1) (d : ℕ) : 1<4*coste (d+1) y := by
  induction d with
  | zero =>
    simp [coste,partes,extra,iterar,peso,p]
    norm_num
  | succ d ih => linarith only [ih,sube (d+1) y]

theorem orden (l : peso j x≤peso j z) : inversa j z≤ inversa j x := by
  unfold inversa
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) l)

theorem antes (a : Ajusta (j+1) d y x) (p : y%2=0) (l : 0<d)
    (t : peso (j+1) x<peso (j+1) z) :
    inversa j z+inversa (j+1) x≤ inversa j x := by
  have e := uno_menos a (anterior p l j)
  have f := faltan (by omega : j≤j+1) z
  have u : peso j x+1≤peso j z := by omega
  have g : (2:ℚ)^j/3^peso j z≤2^j/3^(peso j x+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) u)
  unfold inversa
  rw [e,pow_succ 2]
  apply le_trans (add_le_add_left g _)
  rw [pow_succ]
  field_simp
  linarith

theorem precio (i h x y : ℕ) :
    4*coste (i+h) (junta i h x y)=
      1+∑j ∈ range i,inversa j x+(4*coste h y-1)*inversa i x := by
  rw [junta_coste]
  linarith only [CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma i x]

end CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio
#print axioms CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.sube
#print axioms CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.primero
#print axioms CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.orden
#print axioms CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.antes
#print axioms CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.precio
