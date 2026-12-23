import CodexBUnaSolaCancelacion

/- Codex B · R179. Una prueba adversa para la ley de cancelación.
   Cuando 3x+1 es una potencia de dos, el viajero ya va al uno.
   Determinamos las cancelaciones posibles antes y después. -/
namespace CodexBPrimeroUnImpar
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBRepartoDirecto (exceso entera)
open CodexBDenominadorDelDibujo (comun margen salto)
open CodexBUnaSolaCancelacion (Sello)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x n m j : ℕ}
set_option maxHeartbeats 1350000

theorem ciclo (t : ℕ) :
    (iterar t 1=1 ∨ iterar t 1=2) ∧ 2^t%3 = iterar t 1 := by
  induction t with
  | zero => rw [iterar];decide
  | succ t ih =>
    rw [CodexBVisita.paso,T,pow_succ,Nat.mul_mod,ih.2]
    rcases ih.1 with a|a <;> rw [a] <;> decide

theorem impar (e : 2^m=3*x+1) (r : 2<x) : x%2=1 := by
  cases m with
  | zero => rw [pow_zero] at e;omega
  | succ m => rw [pow_succ] at e;omega

theorem hasta (e : 2^m=3*x+1) (r : 2<x) (h : 0<n) (l : n≤m) :
    iterar n x=2^(m-n) ∧ peso n x=1 ∧ exceso n x=1 := by
  cases n with
  | zero => omega
  | succ j =>
    have a : T x=2^j*2^(m-(j+1)) := by
      rw [T,ite_eq_right (by have := impar e r;omega),←e,←pow_add,
        show j+(m-(j+1))=m-1 by omega]
      conv_lhs => rw [show m=m-1+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
    have b : iterar (j+1) x=2^(m-(j+1)) := by
      rw [iterar,a,CodexBCopiasEnProgresion.quita]
    have c : peso (j+1) x=1 := by
      rw [peso,a,CodexBUnImparEnFechaFija.ceros,impar e r]
    have f := entera (j+1) x
    rw [b,c,←pow_add,Nat.add_sub_of_le l,e,pow_one] at f
    exact ⟨b,c,by omega⟩

theorem llega (e : 2^m=3*x+1) (r : 2<x) : iterar m x=1 ∧ peso m x=1 := by
  have h : 0<m := by by_contra! a;rw [show m=0 by omega,pow_zero] at e;omega
  obtain ⟨g,t,_⟩ := hasta e r h le_rfl
  rw [Nat.sub_self,pow_zero] at g
  exact ⟨g,t⟩

theorem primera (e : 2^m=3*x+1) (r : 2<x) (l : n≤m) : ¬Sello x n := by
  rintro ⟨u,v⟩
  have h : 0<n := by
    by_contra! a
    rw [show n=0 by omega,pow_zero,peso,pow_zero] at u
    omega
  have g : comun n x=1 := Nat.dvd_one.mp (by
    have k : comun n x∣exceso n x := Nat.gcd_dvd_right _ _
    rwa [(hasta e r h l).2.2] at k)
  rw [g] at v
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤n from h)
  omega

theorem despues (e : 2^m=3*x+1) (r : 2<x) (t : ℕ) :
    iterar (m+t) x = iterar t 1 ∧ 3^peso (m+t) x≤3*2^t*iterar t 1 := by
  obtain ⟨f,k⟩ := llega e r
  rw [sumar,f,Cota.sumaPeso,k,f,pow_add,pow_one,mul_assoc]
  have b := BasesPadres.cota t 1
  rw [mul_one] at b
  exact ⟨rfl,Nat.mul_le_mul_left _ b⟩

end CodexBPrimeroUnImpar
#print axioms CodexBPrimeroUnImpar.ciclo
#print axioms CodexBPrimeroUnImpar.impar
#print axioms CodexBPrimeroUnImpar.hasta
#print axioms CodexBPrimeroUnImpar.llega
#print axioms CodexBPrimeroUnImpar.primera
#print axioms CodexBPrimeroUnImpar.despues
