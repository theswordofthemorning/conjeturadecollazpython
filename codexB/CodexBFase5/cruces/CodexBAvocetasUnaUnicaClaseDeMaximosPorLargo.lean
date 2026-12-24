import CodexBAvocetasElUltimoPasoQueHaceMayorElSumando

/- Codex B · R1625 · Avocetas. La igualdad de coste con la palabra extrema obliga a compartir todo el resto binario. Cualquier traslado por un múltiplo de la potencia lo conserva. -/
namespace CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)

theorem pesos (h : inversa j a=inversa j b) : peso j a=peso j b := by
  rw [inversa,inversa,div_eq_div_iff (by positivity) (by positivity)] at h
  exact ((pow_right_strictMono₀ (by norm_num : (1:ℚ)<3)).injective
    (mul_left_cancel₀ (by positivity : (2:ℚ)^j≠0) h)).symm

theorem unico (p : peso j a=peso j b) (t : coste j a=coste j b) :
    a≡b [MOD 2^j] := by
  rw [coste,coste,p] at t
  have e : extra j a=extra j b := by
    exact_mod_cast (div_left_inj' (by positivity : (3:ℚ)^peso j b≠0)).mp t
  have u : 3^peso j b*a+extra j b≡3^peso j b*b+extra j b [MOD 2^j] := by
    have l := identidad j a
    rw [p,e] at l
    rw [←l,←identidad]
    simp [Nat.ModEq]
  have c : Nat.Coprime (2^j) (3^peso j b) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  exact Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) u)

theorem clase (h : Extrema d a) (v : Previa (d+1) b) :
    coste (d+1) a=coste (d+1) b ↔ a≡b [MOD 2^(d+1)] := by
  constructor
  · intro e
    have p := sum_le_sum (s:=range d) (fun _ z=>domina h.1 v (mem_range.mp z).le)
    have l := suma (d+1) b
    have u := suma (d+1) a
    rw [sum_range_succ] at l u
    have f : inversa (d+1) a=inversa (d+1) b := by
      linarith only [p,l,u,e,domina h.1 v le_rfl,final_impar h.2,final_cualquiera d b]
    exact unico (pesos f) e
  intro w
  obtain ⟨f,q⟩ := iguales w le_rfl
  rw [coste,coste,f,q]

theorem traslada (h : Extrema d a) (w : a≡b [MOD 2^(d+1)]) : Extrema d b := by
  have v (j : ℕ) (t : j≤d) := (iguales w (show j≤d+1 by omega)).1
  refine ⟨fun j t=>(v j t).symm.trans (h.1 j t),?_⟩
  have p := (iguales w le_rfl).1
  rw [partes,partes,v d le_rfl,h.2] at p
  omega

end CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo
#print axioms CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo.pesos
#print axioms CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo.unico
#print axioms CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo.clase
#print axioms CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo.traslada
