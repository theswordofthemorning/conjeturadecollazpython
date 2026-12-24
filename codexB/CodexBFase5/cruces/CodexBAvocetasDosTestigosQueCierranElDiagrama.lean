import CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida

/- Codex B · R1555 · Avocetas. En un múltiplo de tres basta conocer un encuentro al primer paso propio y cualquier descenso para acotar todas las esquinas. -/
namespace CodexBAvocetasDosTestigosQueCierranElDiagrama
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida (Muchas progresion)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (largo menor)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}

theorem multiplo (h : 3∣iterar k x) : 3∣x ∧ iterar k x≤x := by
  induction k generalizing x with
  | zero =>
    rw [iterar] at h ⊢
    exact ⟨h,le_rfl⟩
  | succ k ih =>
    rw [iterar] at h ⊢
    obtain ⟨a,l⟩ := ih h
    have q : 3∣x ∧ T x≤x := by
      rw [T] at a ⊢
      split at a <;> split <;> omega
    exact ⟨q.1,l.trans q.2⟩

theorem no_cero (h : 3∣n) : ¬Cita n 0 k := by
  rintro ⟨x,t,e⟩
  rw [iterar] at e
  have u := (multiplo (k:=k) (x:=x) (by rwa [e])).2
  exact t.not_ge (e ▸ u)

theorem basta (h : 3∣n) (v : iterar D n<n) (c : Cita n 1 k) :
    Termina n (max D k) := by
  intro i j a
  have t : 1≤ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun z=>no_cero (k:=j) h (z ▸ a.1))
  have u : i≤D := le_of_not_gt fun l=>l.ne
    (a.2 D l.le 0 (Nat.zero_le _) ⟨_,v,by rw [iterar]⟩).1
  have w : j≤k := le_of_not_gt fun l=>l.ne (a.2 1 t k l.le c).2
  exact ⟨u.trans (le_max_left ..),w.trans (le_max_right ..)⟩

end CodexBAvocetasDosTestigosQueCierranElDiagrama
#print axioms CodexBAvocetasDosTestigosQueCierranElDiagrama.multiplo
#print axioms CodexBAvocetasDosTestigosQueCierranElDiagrama.no_cero
#print axioms CodexBAvocetasDosTestigosQueCierranElDiagrama.basta
