import CodexBAvocetasElPrimerRivalDeLaComparacion

/- Codex B · R1848 · Avocetas. Con un retraso máximo g del socio basta reservar el logaritmo entero en base tres de tres medios por dos elevado a g. -/
namespace CodexBAvocetasSoloCuentanLosTritosDelRetraso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace empate)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial opcion existe_inicial cola razon)

def tritos (g : ℕ) := Nat.log 3 (3*2^g/2)

theorem acota (l : 2*3^z≤3*2^g) : z≤tritos g := by
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

theorem mon (l : g≤h) : tritos g≤tritos h :=
  Nat.log_mono_right (Nat.div_le_div_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) l)))

theorem sube_peso (a : 2*(2^d*3^w)≤3*(2^k*3^u)) (l : k≤d+g) :
    w≤u+tritos g := by
  rcases le_total w u with t|t
  · exact t.trans (Nat.le_add_right ..)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
  apply Nat.add_le_add_left
  apply acota
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d*3^u by positivity)
  calc
    _ = 2*(2^d*3^(u+z)) := by rw [pow_add];ring
    _ ≤ _ := a
    _ ≤ 3*(2^(d+g)*3^u) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))
    _ = _ := by rw [pow_add];ring

theorem exceso (m : Inicial n d k x) (l : k≤d+g) :
    peso k x≤peso d n+tritos g := by
  rcases Nat.eq_zero_or_pos k with rfl|p
  · rw [peso];exact Nat.zero_le _
  exact sube_peso (razon m p) l

end CodexBAvocetasSoloCuentanLosTritosDelRetraso
#print axioms CodexBAvocetasSoloCuentanLosTritosDelRetraso.acota
#print axioms CodexBAvocetasSoloCuentanLosTritosDelRetraso.mon
#print axioms CodexBAvocetasSoloCuentanLosTritosDelRetraso.sube_peso
#print axioms CodexBAvocetasSoloCuentanLosTritosDelRetraso.exceso
