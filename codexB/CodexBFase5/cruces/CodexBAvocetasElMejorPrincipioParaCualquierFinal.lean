import CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio

/- Codex B · R1769 · Avocetas. Un único perfil da el mayor sumando cuando se prescriben al menos dos paridades finales. -/
namespace CodexBAvocetasElMejorPrincipioParaCualquierFinal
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

theorem cuenta (a : Ajusta i d y x) (v : Previa (i+d+1) (junta i (d+1) z y))
    (l : k≤ i) : ∑j ∈ range k,inversa j z≤∑j ∈ range k,inversa j x :=
  sum_le_sum fun _ t=>orden (mejor a v ((mem_range.mp t).le.trans l))

theorem terminal (a : Ajusta i d y x) (v : Previa (i+d+1) (junta i (d+1) z y))
    (l : 0<d) (t : peso i x<peso i z) :
    coste (i+(d+1)) (junta i (d+1) z y)<coste (i+(d+1)) (junta i (d+1) x y) := by
  have c : inversa i z< inversa i x :=
    div_lt_div_of_pos_left (by positivity) (by positivity)
      (pow_lt_pow_right₀ (by norm_num) t)
  have e := precio i (d+1) x y
  have f := precio i (d+1) z y
  rcases Nat.mod_two_eq_zero_or_one y with p|p
  · obtain _|j := i
    · simp [peso] at t
    have u := antes a p l t
    rw [sum_range_succ] at e f
    have b : 0≤coste (d+1) y := by unfold coste;positivity
    linarith only [e,f,u,cuenta a v (by omega : j≤j+1),positiva (j+1) z,
      mul_nonneg b (sub_nonneg.mpr c.le)]
  have b := mul_lt_mul_of_pos_left c (sub_pos.mpr (primero p d))
  linarith only [e,f,b,cuenta a v le_rfl]

theorem suma_igual (a : Ajusta i d y x) (v : Previa (i+d+1) (junta i (d+1) z y))
    (e : peso i x=peso i z)
    (b : coste (i+(d+1)) (junta i (d+1) x y)≤coste (i+(d+1)) (junta i (d+1) z y)) :
    x≡z [MOD 2^i] := by
  apply mismo_resto
  intro j l
  rcases lt_or_eq_of_le l with r|rfl
  · by_contra q
    have t : peso j x<peso j z := lt_of_le_of_ne (mejor a v l) q
    have f : inversa j z< inversa j x :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (pow_lt_pow_right₀ (by norm_num) t)
    have u := sum_lt_sum (s:=range i) (fun k h=>orden (mejor a v (mem_range.mp h).le))
      ⟨j,mem_range.mpr r,f⟩
    have p := precio i (d+1) x y
    rw [show inversa i x=inversa i z by rw [inversa,inversa,e]] at p
    linarith only [p,precio i (d+1) z y,b,u]
  exact e

theorem optimo (a : Ajusta i d y x) (v : Previa (i+d+1) (junta i (d+1) z y))
    (l : 0<d) :
    coste (i+(d+1)) (junta i (d+1) z y)≤coste (i+(d+1)) (junta i (d+1) x y) ∧
    (coste (i+(d+1)) (junta i (d+1) x y)≤coste (i+(d+1)) (junta i (d+1) z y) →
      x≡z [MOD 2^i]) := by
  rcases lt_or_eq_of_le (mejor a v le_rfl) with t|t
  · have q := terminal a v l t
    exact ⟨q.le,fun p=>(q.not_ge p).elim⟩
  refine ⟨?_,suma_igual a v t⟩
  have p := precio i (d+1) x y
  rw [show inversa i x=inversa i z by rw [inversa,inversa,t]] at p
  linarith only [p,precio i (d+1) z y,cuenta a v le_rfl]

end CodexBAvocetasElMejorPrincipioParaCualquierFinal
#print axioms CodexBAvocetasElMejorPrincipioParaCualquierFinal.cuenta
#print axioms CodexBAvocetasElMejorPrincipioParaCualquierFinal.terminal
#print axioms CodexBAvocetasElMejorPrincipioParaCualquierFinal.suma_igual
#print axioms CodexBAvocetasElMejorPrincipioParaCualquierFinal.optimo
