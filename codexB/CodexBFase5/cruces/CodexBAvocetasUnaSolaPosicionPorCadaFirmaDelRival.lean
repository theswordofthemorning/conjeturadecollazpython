import CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero

/- Codex B · R1844 · Avocetas. Los residuos de los primeros bits bastan para reconstruir el origen del primer rival a partir del extremo superior. -/
namespace CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta bajo tres)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio (techo candidato lista_corta obtiene localiza cuenta_candidatos)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos)
open CodexBAvocetasDiecinueveVeinteavos (sumaTotal raiz potencia)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero (prefijo proporcion firma radio intervalo)

def bits (n k : ℕ) := Nat.log 2 (radio n k)+1

theorem rango (a : 0<n) (p : 0<k) :
    0<bits n k ∧ bits n k≤min n k ∧ radio n k<2^bits n k ∧
    2^bits n k≤2*max 1 (radio n k) := by
  unfold bits
  refine ⟨Nat.succ_pos _,?_,Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  · rcases Nat.eq_zero_or_pos (radio n k) with h|h
    · rw [h,Nat.log_zero_right]; omega
    have s := Nat.log_lt_self 2 h.ne'
    unfold radio at *
    omega
  rw [pow_succ,mul_comm]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_zero_or_pos (radio n k) with h|h
  · rw [h]; decide
  exact (Nat.pow_log_le_self _ h.ne').trans (le_max_right ..)

theorem resta (h : x≤v) (l : v-x<P) :
    (v+P-x%P)%P=v-x := by
  have t : x%P≤P := (Nat.mod_lt x (by omega : 0<P)).le
  have q : v+P-x%P≡v-x [MOD P] := by
    apply (Nat.mod_modEq x P).add_right_cancel
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel h]
    exact Nat.add_mod_right v P
  exact Eq.trans q (Nat.mod_eq_of_lt l)

def candidato_unico (n y k i : ℕ) :=
  let v := techo n y k
  let P := 2^bits n k
  v-(v+P-i)%P

def residuos (n y k : ℕ) :=
  (candidatos (bits n k)).image (candidato_unico n y k)

theorem entra (m : Primero n y k x) (p : 0<k) :
    x∈residuos n y k := by
  have a := m.1
  obtain ⟨u,t,v,_⟩ := rango (by omega : 0<n) p
  obtain ⟨w,l⟩ := intervalo m p
  refine mem_image.mpr ⟨_,firma m u t,?_⟩
  unfold candidato_unico
  dsimp only
  rw [resta w (lt_of_le_of_lt l v)]
  omega

end CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival
#print axioms CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival.rango
#print axioms CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival.resta
#print axioms CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival.entra
