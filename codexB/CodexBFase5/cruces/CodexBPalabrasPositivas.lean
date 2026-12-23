import CodexBPesoDeCadaResiduo

/- Codex B · Las posiciones impares ya están ordenadas dentro del
   plazo. Si una palabra es compatible módulo 3^r con el destino
   positivo, entonces el origen reconstruido es positivo. -/
namespace CodexBPalabrasPositivas
open Salidas (T iterar)
open Reinicios (peso)
open CodexBOrdenarImpares (Realiza agrega vacia)
attribute [local irreducible] T iterar peso
variable {A x z L r k : ℕ}
set_option maxHeartbeats 1900000

inductive Palabra : ℕ → ℕ → ℕ → Prop
  | cero : Palabra 0 0 0
  | par {L r A : ℕ} : Palabra L r A → Palabra (L+1) r A
  | impar {L r A : ℕ} : Palabra L r A → Palabra (L+1) (r+1) (3*A+2^L)

theorem formula (N x : ℕ) :
    ∃ A, Palabra N (peso N x) A ∧ 3^peso N x*x+A=2^N*iterar N x := by
  induction N with
  | zero => exact ⟨0,by rw [peso];exact .cero,by simp [peso,iterar]⟩
  | succ N ih =>
    obtain ⟨A,t,g⟩ := ih
    let z := iterar N x
    rw [Cota.sumaPeso,peso,peso,add_zero,CodexBVisita.paso]
    by_cases e : z%2=0
    · have q : 2*T z=z := by unfold T;rw [ite_eq_left e];omega
      rw [show iterar N x%2=0 from e,Nat.add_zero,pow_succ 2,mul_assoc (2^N),q]
      exact ⟨_,.par t,g⟩
    have r : 2*T z=3*z+1 := by rw [T,ite_eq_right e];omega
    rw [show iterar N x%2=1 by unfold z at e;omega,pow_succ 2,mul_assoc (2^N),r]
    refine ⟨_,.impar t,?_⟩
    change 3^(peso N x+1)*x+(3*A+2^N)=2^N*(3*iterar N x+1)
    calc
      _=3*(3^peso N x*x+A)+2^N := by rw [pow_succ];ring
      _=_ := by rw [g];ring

theorem realiza (h : Palabra L r A) : Realiza r A L := by
  induction h with
  | cero => exact vacia _
  | par _ t => exact fun _ f=>t _ (Nat.le_of_succ_le f)
  | impar _ t => exact agrega t le_rfl

theorem retrocede (v : 0<z) (e : 3*A+2^L ≡ 2^(L+1)*z [MOD 3^(r+1)]) :
    ∃ y, 0<y ∧ 3*y+1=2*z ∧ A ≡ 2^L*y [MOD 3^r] := by
  rw [pow_succ 2,mul_assoc (2^L),pow_succ' 3] at e
  have p := e.of_dvd (dvd_mul_right 3 (3^r))
  have s : 2^L*1 ≡ 3*A+2^L [MOD 3] := by
    rw [mul_one,add_comm];exact (show 2^L+3*A ≡ 2^L [MOD 3] from
      Nat.add_mul_mod_self_left _ _ _).symm
  have a := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 2).pow_right L) (s.trans p)
  rw [Nat.ModEq] at a
  let y := (2*z-1)/3
  have g : 3*y+1=2*z := by unfold y;omega
  refine ⟨y,by omega,g,?_⟩
  rw [←g,show 2^L*(3*y+1)=3*(2^L*y)+2^L by ring] at e
  exact Nat.ModEq.mul_left_cancel' (by decide : 3≠0) (Nat.ModEq.add_right_cancel' _ e)

theorem positivo (h : Palabra L r A) (v : 0<z) (e : A ≡ 2^L*z [MOD 3^r]) :
    ∃ x, 0<x ∧ 3^r*x+A=2^L*z := by
  induction h generalizing z with
  | cero => exact ⟨z,v,by simp⟩
  | @par L r A _ t =>
    rw [pow_succ,mul_assoc] at e ⊢
    exact t (by positivity : 0<2*z) e
  | @impar L r A _ t =>
    obtain ⟨y,b,g,p⟩ := retrocede v e
    obtain ⟨x,f,c⟩ := t b p
    refine ⟨x,f,?_⟩
    calc
      _=3*(3^r*x+A)+2^L := by rw [pow_succ];ring
      _=2^L*(3*y+1) := by rw [c];ring
      _=_ := by rw [g,pow_succ,mul_assoc]

end CodexBPalabrasPositivas
#print axioms CodexBPalabrasPositivas.formula
#print axioms CodexBPalabrasPositivas.realiza
#print axioms CodexBPalabrasPositivas.retrocede
#print axioms CodexBPalabrasPositivas.positivo
