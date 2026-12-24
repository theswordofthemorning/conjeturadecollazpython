import CodexBAvocetasDosLogaritmosEnUnaFranja

/- Codex B · R1137 · Avocetas. Dos formas enteras en logaritmos de dos y tres no pueden ser pequeñas en escalas tan separadas con los coeficientes binarios acotados. El determinante tendría módulo entre cero y uno. -/
namespace CodexBAvocetasElDeterminanteDeDosEscalas
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)
open CodexBAvocetasLosExponentesDeUnaCita (Casi cancela cita)
open Real (log)
open CodexBAvocetasDosLogaritmosEnUnaFranja (recta Estrecha estrecha)

theorem tercio : (1:ℝ)/2<log 3 := by
  have u := Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ)⁻¹)
  rw [Real.log_inv] at u
  linarith

theorem salto {z : ℤ} (b : |(z:ℝ)*log 3|≤1/2) : z=0 := by
  by_contra h
  have r : 1≤|(z:ℝ)| := by rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs h
  rw [abs_mul,abs_of_pos (by linarith [tercio] : 0<log 3)] at b
  nlinarith [tercio]

theorem incompatible {u v i j : ℤ} {D : ℝ} (d : 1≤D)
    (a : |(u:ℝ)|≤D) (b : |(i:ℝ)|≤D)
    (p : 0<recta u v) (q : 0<recta i j)
    (x : 16*D*recta u v≤1) (y : 16*D*recta i j≤1)
    (w : D*recta i j<recta u v) : False := by
  have z : i≠0 := by
    rintro rfl
    simp only [recta,Int.cast_zero,zero_mul,zero_add] at q y
    have e := salto (z:=j) (by rw [abs_of_pos q];nlinarith)
    rw [e,Int.cast_zero,zero_mul] at q
    exact lt_irrefl _ q
  have r : 1≤|(i:ℝ)| := by rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs z
  have h : ((i*v-u*j:ℤ):ℝ)*log 3=(i:ℝ)*recta u v-u*recta i j := by
    unfold recta
    push_cast
    ring
  have c : |(i:ℝ)*recta u v|≤D*recta u v := by
    rw [abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_right b p.le
  have e : |(u:ℝ)*recta i j|≤D*recta i j := by
    rw [abs_mul,abs_of_pos q]
    exact mul_le_mul_of_nonneg_right a q.le
  have g := salto (z:=i*v-u*j) (by
    rw [h]
    exact le_trans (abs_sub ..) (by linarith))
  rw [g,Int.cast_zero,zero_mul] at h
  have m := sub_eq_zero.mp h.symm
  have l : recta u v≤|(i:ℝ)*recta u v| := by
    rw [abs_mul,abs_of_pos p]
    exact le_mul_of_one_le_left p.le r
  rw [m] at l
  exact w.not_ge (l.trans e)

end CodexBAvocetasElDeterminanteDeDosEscalas
#print axioms CodexBAvocetasElDeterminanteDeDosEscalas.tercio
#print axioms CodexBAvocetasElDeterminanteDeDosEscalas.salto
#print axioms CodexBAvocetasElDeterminanteDeDosEscalas.incompatible
