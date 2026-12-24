import CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos
import CodexBLeyUniformeDatos

/- Codex B · R1528 · Avocetas. La tabla periódica controla el perfil completo en el sentido preciso de la ley uniforme del laboratorio. -/
namespace CodexBAvocetasLaAproximacionDeLaListaInfinita
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte completo)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasElPeriodoDeLaPruebaConCorte (todos)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (escala minimo tabla perfil alto precisa)
open Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBDatosEnFilas (recta conjunto)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
variable {δ : ((ℕ → Prop) → Prop) → ℝ} {ε μ : ℝ}

theorem modulo (B : ℕ) : Tabla (escala B) (tabla B) := by
  intro n m h
  funext d
  unfold tabla
  rw [show n%escala B=m%escala B from h]

theorem cantidad (t : minimo B≤N) :
    2^B*cuenta (dif perfil (tabla B)) N≤N := by
  obtain ⟨R,l,h⟩ := precisa t
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) l
  intro n w
  obtain ⟨u,v⟩ := mem_filter.mp w
  exact Classical.byContradiction fun z=>v (h n (mem_range.mp u) z).symm

theorem ajuste (B : ℕ) : Ajuste perfil (tabla B) ((1/2:ℝ)^B) := by
  refine (eventually_ge_atTop (minimo B)).mono (fun N t=>?_ )
  have q : (2:ℝ)^B*cuenta (dif perfil (tabla B)) N≤N := by exact_mod_cast cantidad t
  rw [div_pow,one_pow,one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact q

theorem aproxima : Aproximable perfil := by
  intro ε e
  obtain ⟨B,t⟩ := exists_pow_lt_of_lt_one e (show (1/2:ℝ)<1 by norm_num)
  refine ⟨escala B,tabla B,alto B,modulo B,?_⟩
  exact (ajuste B).mono (fun N u=>u.trans (mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg N)))

end CodexBAvocetasLaAproximacionDeLaListaInfinita
#print axioms CodexBAvocetasLaAproximacionDeLaListaInfinita.modulo
#print axioms CodexBAvocetasLaAproximacionDeLaListaInfinita.cantidad
#print axioms CodexBAvocetasLaAproximacionDeLaListaInfinita.ajuste
#print axioms CodexBAvocetasLaAproximacionDeLaListaInfinita.aproxima
