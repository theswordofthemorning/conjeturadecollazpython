import CodexBAvocetasElPeriodoDeLaPruebaConCorte

/- Codex B · R1527 · Avocetas. Se puede usar sólo el resto del origen, con el mismo módulo y plazo para decidir todas las respuestas estimadas fuera de una fracción prefijada. -/
namespace CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte completo)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasElPeriodoDeLaPruebaConCorte (todos)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}

def escala (B : ℕ) := paso (corte (B+1))
def minimo (B : ℕ) := 2^(B+1)*escala B
def tabla (B n d : ℕ) := Estima (corte (B+1)) d (escala B+n%escala B)
def perfil (n d : ℕ) := Solo d n

theorem alto (B : ℕ) : 0<escala B := by rw [escala,seis];positivity

theorem alcanza (B : ℕ) : 2^(corte (B+1))≤minimo B := by
  rw [minimo,escala,seis]
  exact (Nat.pow_le_pow_left (by decide : 2≤6) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem periodica (B n : ℕ) : tabla B (n+escala B)=tabla B n := by
  funext d
  simp [tabla]

theorem misma (l : escala B≤n) (d : ℕ) :
    tabla B n d ↔ Estima (corte (B+1)) d n := by
  have q := Nat.div_pos l (alto B)
  have e : escala B+n%escala B+escala B*(n/escala B-1)=n := by
    have a := Nat.mod_add_div n (escala B)
    have v := congrArg (fun k=>escala B*k) (Nat.sub_add_cancel (show 1≤n/escala B from q))
    rw [Nat.mul_succ] at v
    omega
  have u := todos (H:=corte (B+1)) (Nat.le_add_right (escala B) (n%escala B))
    (n/escala B-1) d
  change Estima (corte (B+1)) d (escala B+n%escala B+escala B*(n/escala B-1)) ↔ tabla B n d at u
  rw [e] at u
  exact u.symm

theorem precisa (t : minimo B≤N) :
    ∃R : Finset ℕ,2^B*R.card≤N ∧ ∀n,n<N → n∉R → tabla B n=perfil n := by
  obtain ⟨R,a,h⟩ := completo ((alcanza B).trans t)
  refine ⟨range (escala B) ∪ R,?_,fun n u l=>?_⟩
  · have v := Nat.mul_le_mul_left (2^B) (card_union_le (range (escala B)) R)
    rw [card_range,mul_add] at v
    unfold minimo at t
    rw [pow_succ',mul_assoc] at t a
    omega
  rw [mem_union,mem_range] at l
  have b : escala B≤n := le_of_not_gt fun q=>l (Or.inl q)
  funext d
  exact propext ((misma b d).trans (h n ((alto B).trans_le b) u (fun x=>l (Or.inr x)) d))

end CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos
#print axioms CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.alto
#print axioms CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.alcanza
#print axioms CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.periodica
#print axioms CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.misma
#print axioms CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.precisa
