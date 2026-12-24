import CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas

/- Codex B · R1547 · Avocetas. La alineación equivale a situar el cociente entre una y dos veces la altura y obliga a que la subida sea más larga que cada reloj rival. -/
namespace CodexBAvocetasLaDobleDesigualdadDelAjuste
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)
open CodexBAvocetasUnaFranjaInaccesibleDesdeMenores (no_llega)
open CodexBAvocetasNadieSeAdelantaDuranteLaSubida (libre)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open Filter Topology
variable {α β γ ε : ℝ}
open CodexBAvocetasDosRazonesCasiIguales (junta razon)
open CodexBAvocetasAjustarElPasoPorUnMultiplo (ajusta)
variable {P Q₀ : Finset ℕ}
open CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso (periodo cumple conserva)
open CodexBAvocetasUnConjuntoDeAlturasCompatibles (valor Lista mueve cantidad sube agrega)
open CodexBAvocetasTantasAlturasComoSeQuiera (Juntas muchas)
open CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas (Alineadas alinea)

def Ajuste (R k e : ℕ) :=
  k<R ∧ 2^k*3^R<3^k*2^R*2^e ∧ 3^k*2^R*2^e<2*(2^k*3^R)

theorem entero (l : 2≤e) (a : (3/2:ℝ)^R<valor k e) (b : valor k e<2*(3/2:ℝ)^R) :
    Ajuste R k e := by
  unfold valor at a b
  have t : (2:ℝ)≤2^e := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤e by omega)
  have u : (3/2:ℝ)^k<(3/2:ℝ)^R := by
    have z := mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ)≤(3/2:ℝ)^k)
    linarith only [b,z]
  refine ⟨(pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<3/2)).mp u,?_⟩
  rw [div_pow,div_pow] at a b
  field_simp at a b
  have x : (2:ℝ)^k*3^R<3^k*2^R*2^e := by linarith only [a]
  have y : (3:ℝ)^k*2^R*2^e<2*(2^k*3^R) := by linarith only [b]
  exact ⟨by exact_mod_cast x,by exact_mod_cast y⟩

theorem previo (a : Ajuste R k e) (t : s<e) :
    3^k*2^R*2^s<2^k*3^R := by
  have h := Nat.mul_le_mul_left (3^k*2^R)
    (Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤e from t))
  rw [pow_succ,←mul_assoc] at h
  have u := h.trans_lt a.2.2
  omega

end CodexBAvocetasLaDobleDesigualdadDelAjuste
#print axioms CodexBAvocetasLaDobleDesigualdadDelAjuste.entero
#print axioms CodexBAvocetasLaDobleDesigualdadDelAjuste.previo
