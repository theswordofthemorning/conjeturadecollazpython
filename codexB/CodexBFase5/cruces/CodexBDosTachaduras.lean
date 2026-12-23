import CodexBTreintaYNueve

/- Codex B · Dos pares de subfamilias. La misma traslación que
   identifica los patrones lleva cada índice descartado del primer
   ejemplo a uno del segundo. Los viajeros que los tachan cambian. -/
namespace CodexBDosTachaduras
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBDosExcepciones CodexBTextoDeUves
open CodexBNudoDeV (dentro)
open CodexBPrevioDeV CodexBRedDeOmar
variable {r s t u : ℕ}

set_option maxRecDepth 60000 in
theorem cuatro : Padre 119899 ∧ Padre 327679 ∧ Padre 91 ∧ Padre 111 :=
  by unfold Padre;decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
theorem traslada (p : Cita r s 14 (P r u) (P s t)) (w : CodexBCorteCatorce.tritos r=9) (n : ℕ) :
    Cita r s 14 (P r (u+2^14*n)) (P s (t+3^9*n)) := by
  have a := CodexBTrasladoDeFilas.mueve ((simple (.una r s) _ _).mpr p) n
  have e : CodexBFilasDeLectura.total [.una r s]=9 := w
  rw [e,show largo [.una r s]=1 from rfl,mul_one,P,P,add_assoc,add_assoc,
    ←mul_add,←mul_add] at a
  exact (simple _ _ _).mp a

theorem hacia327679 (n : ℕ) :
    Cita 119899 327679 14 (P 119899 (1263+2^14*n)) (P 327679 (1517+3^9*n)) := by
  apply traslada _ (by decide +kernel)
  exact ⟨dentro cuatro.1 _,dentro cuatro.2.1 _,by decide +kernel⟩

theorem hacia111 (n : ℕ) :
    Cita 91 111 14 (P 91 (2^14*n)) (P 111 (3^9*n)) := by
  have a : Cita 91 111 14 (P 91 0) (P 111 0) :=
    ⟨dentro cuatro.2.2.1 _,dentro cuatro.2.2.2 _,by decide +kernel⟩
  simpa only [zero_add] using traslada a (by decide +kernel) n

theorem juntos (n : ℕ) :
    ¬Minima (P 327679 (1517+3^9*n)) ∧
    ¬Minima (P 111 (1517+3^9*n+47945975647)) := by
  have a : previo (P 327679 (1517+3^9*n)) := ⟨.una 119899 327679,_,hacia327679 n⟩
  have b : previo (P 111 (1517+3^9*n+47945975647)) := by
    rw [show 1517+3^9*n+47945975647=3^9*(2435908+n) by omega]
    exact ⟨.una 91 111,_,hacia111 _⟩
  exact ⟨CodexBCuatroDescartes.aplica (.inl a),CodexBCuatroDescartes.aplica (.inl b)⟩

end CodexBDosTachaduras
#print axioms CodexBDosTachaduras.hacia327679
#print axioms CodexBDosTachaduras.hacia111
#print axioms CodexBDosTachaduras.juntos
