import CodexBCorteDeLaRed
import CodexBDesfaseDiez

/- Codex B · En un tramo con todas las pendientes de prefijo
   al menos uno, cada paso par añade como máximo media unidad
   al trasladar la coordenada z+1 al punto de partida. -/
namespace CodexBMedioPorPar
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {d x j : ℕ}

def alto (x d : ℕ) := ∀ i, 0 < i → i≤d → 2^i≤3^peso i x

theorem paso (d x : ℕ) :
    iterar (d+1) x=T (iterar d x) ∧
    peso (d+1) x=peso d x+iterar d x%2 := by
  rw [sumar d,Cota.sumaPeso d]
  simp only [iterar,peso,add_zero,and_self]

theorem medio (p : alto x d) :
    2*2^d*(iterar d x+1) ≤ 3^peso d x*(2*(x+1)+(d-peso d x)) := by
  induction d with
  | zero => simp only [iterar,peso,pow_zero,tsub_self,add_zero,mul_one,one_mul,le_refl]
  | succ d ih =>
    have e := p (d+1) (by omega) le_rfl
    have a := ih (fun i l h=>p i l (by omega))
    have b := CodexBTrazo.cota d x
    obtain ⟨v,w⟩ := paso d x
    rw [v,w]
    rcases Nat.mod_two_eq_zero_or_one (iterar d x) with f|f
    · rw [w,f,add_zero] at e
      have h : 2*(T (iterar d x)+1)=(iterar d x+1)+1 := by rw [T];split <;> omega
      rw [f,add_zero,show d+1-peso d x=d-peso d x+1 by omega,←add_assoc,
        mul_add (3^peso d x) _ 1,mul_one,mul_right_comm 2 (2^(d+1)),h,mul_comm _ (2^(d+1)),
        mul_add _ _ 1,mul_one,pow_succ' 2 d]
      rw [pow_succ' 2 d] at e
      exact Nat.add_le_add a e
    have h : 2*(T (iterar d x)+1)=3*(iterar d x+1) := by rw [T];split <;> omega
    rw [f,Nat.add_sub_add_right,pow_succ' 3,mul_right_comm 2 (2^(d+1)),h]
    calc
      _ = 3*(2*2^d*(iterar d x+1)) := by rw [pow_succ' 2 d];ring
      _ ≤ 3*(3^peso d x*(2*(x+1)+(d-peso d x))) := Nat.mul_le_mul_left _ a
      _ = _ := by ring

theorem sube (p : viajero x) (u : j≤16) : alto x j := by
  intro i l h
  have a := (CodexBArranque.rasgo (CodexBPadresAltos.todas p)).2.2.1 i l (h.trans u)
  rw [CodexBNudoDeV.origen (en p),CodexBArranque.traslada _ (h.trans u)]
  exact a.le

theorem pares (p : viajero x) (u : j≤16) : j-peso j x≤5 := by
  have e := CodexBNudoDeV.origen (en p)
  have l := (CodexBCincoPuertas.ancho (en p)).1
  have m : 11≤peso 16 x := by
    rw [e,CodexBArranque.traslada _ le_rfl]
    exact l
  obtain ⟨k,f⟩ := Nat.exists_eq_add_of_le u
  rw [f,Cota.sumaPeso] at m
  have h := CodexBTrazo.cota k (iterar j x)
  omega

theorem cota (p : viajero x) (u : j≤16) :
    2^j*(iterar j x+1)<3^peso j x*(x+5) := by
  have h := medio (sube p u)
  have e := pares p u
  have f := Nat.mul_lt_mul_of_pos_left (show 2*(x+1)+(j-peso j x)<2*(x+5) by omega)
    (by positivity : 0<3^peso j x)
  rw [mul_assoc] at h
  rw [mul_left_comm] at f
  exact Nat.lt_of_mul_lt_mul_left (h.trans_lt f)

end CodexBMedioPorPar
#print axioms CodexBMedioPorPar.medio
#print axioms CodexBMedioPorPar.cota
