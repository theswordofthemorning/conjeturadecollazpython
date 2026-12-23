import CodexBTresCabeceras

/- Codex B · Las tres ecuaciones que sobreviven a la primera
   lectura no admiten que el otro origen tenga una entrada. -/
namespace CodexBTresResiduos
open Salidas Reinicios CodexBRestosDeEntrada CodexBArranque QuinceMenos

def fuera (v : ℕ) := v%19683∉catorce ∧ v%6561∉veintiocho
instance (v : ℕ) : Decidable (fuera v) := by unfold fuera;infer_instance
def veto (n : ℕ) :=
    (n%9=8 → fuera ((n-26)/9)) ∧
    (n%27=23 → fuera ((n-50)/27)) ∧
    (n%9=4 → fuera ((n-22)/9))
instance (n : ℕ) : Decidable (veto n) := by unfold veto;infer_instance

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 60000 in
theorem comprueba : pendientes.all (fun r=>decide (veto (4*iterar 16 r)))=true :=
  by decide +kernel

attribute [local irreducible] T iterar peso pendientes catorce veintiocho
variable {r w v : ℕ}

theorem fuera_si (p : CodexBNudoDeV.En r w)
    (h : 4*iterar 16 w=9*v+26 ∨ 4*iterar 16 w=27*v+50 ∨ 4*iterar 16 w=9*v+22) :
    fuera v := by
  have u : veto (4*iterar 16 r) := of_decide_eq_true (List.all_eq_true.mp comprueba _ p.1)
  have e := prefijo p
  have g : 50≤4*iterar 16 r := by
    have k := (CodexBArranque.mayor (CodexBPadresAltos.todas p.1)
      (CodexBTachaPadres.padres.2 _ p.1).1 0).2
    rw [P,mul_zero,add_zero] at k
    have l : 6≤r := by
      by_contra! t
      have a := (CodexBCincoPuertas.ancho p).1
      interval_cases r <;> exact absurd a (by decide +kernel)
    omega
  have trans (a : ℕ) (h : fuera a) (m : a%19683=v%19683) : fuera v :=
    ⟨by rw [←m];exact h.1,by rw [show v%6561=a%6561 by omega];exact h.2⟩
  rcases h with h|h|h
  · exact trans _ (u.1 (by omega)) (by omega)
  · exact trans _ (u.2.1 (by omega)) (by omega)
  exact trans _ (u.2.2 (by omega)) (by omega)

end CodexBTresResiduos
#print axioms CodexBTresResiduos.comprueba
#print axioms CodexBTresResiduos.fuera_si
