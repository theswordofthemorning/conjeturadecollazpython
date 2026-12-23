import CodexBRelojOptimo

/- Codex B · Todos los términos independientes de la fórmula de T.
   Añadir el último impar en posición i cambia c por 3c+2^i.
   La congruencia basta incluso para destinos pequeños. -/
namespace CodexBCorreccion
open Salidas Reinicios CodexBTrazo
variable {x y d k r c w i j z a : ℕ}

inductive Forma : ℕ → ℕ → ℕ → Prop
| vacia (d : ℕ) : Forma d 0 0
| agrega {d i w c : ℕ} (l : i<d) (h : Forma i w c) : Forma d (w+1) (3*c+2^i)

theorem alarga (h : Forma i w c) (l : i≤d) : Forma d w c := by
  cases h with
  | vacia => exact .vacia _
  | agrega t p => exact .agrega (t.trans_le l) p

theorem ajusta (t : Trazo d w x y) :
    ∃ c, Forma d w c ∧ 2^d*y=c+3^w*x := by
  induction d generalizing w y with
  | zero =>
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨0,.vacia _,by simp [iterar,peso]⟩
  | succ d h =>
    obtain ⟨c,p,e⟩ := h (w:=peso d x) (y:=iterar d x) ⟨rfl,rfl⟩
    obtain ⟨f,g⟩ := t
    rw [CodexBVisita.paso] at f
    rw [Cota.sumaPeso,show peso 1 (iterar d x)=iterar d x%2 by simp [peso]] at g
    rcases show iterar d x%2=0 ∨ iterar d x%2=1 by omega with u|u
    · rw [u,add_zero] at g
      subst w
      refine ⟨c,alarga p (by omega),?_⟩
      rw [pow_succ,mul_assoc,show 2*y=iterar d x by unfold T at f;split at f <;> omega,e]
    rw [u] at g
    subst w
    refine ⟨_,.agrega (Nat.lt_succ_self _) p,?_⟩
    rw [pow_succ,mul_assoc,show 2*y=3*iterar d x+1 by unfold T at f;split at f <;> omega,
      mul_add,mul_one,mul_left_comm,e,pow_succ]
    ring

theorem ultimo (v : 0<y) (l : i<d)
    (h : 2^d*y ≡ 2^i+3*a [MOD 3*3^k]) :
    ∃ z, 0<z ∧ 2^i*z ≡ a [MOD 3^k] ∧ Trazo (d-i) 1 z y := by
  obtain ⟨j,b⟩ := Nat.exists_eq_add_of_le l.le
  rw [b,pow_add,mul_assoc] at h
  let u := 2^j*y
  have p : u ≡ 1 [MOD 3] := by
    have q : 2^i*u ≡ 2^i*1 [MOD 3] := by
      rw [mul_one]
      have t := h.of_dvd (dvd_mul_right _ _)
      exact t.trans (show 2^i+3*a ≡ 2^i [MOD 3] from Nat.add_mul_mod_self_left _ _ _)
    exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right i) q
  have s : 1<u := (Nat.one_lt_pow (by omega : j≠0) (by decide : 1<2)).trans_le
    (Nat.le_mul_of_pos_right _ v)
  unfold Nat.ModEq at p
  let z := u/3
  have e : u=1+3*z := by unfold z;omega
  have f : 2^i*z ≡ a [MOD 3^k] := by
    change 2^i*u ≡ _ [MOD _] at h
    rw [e,mul_add,mul_one,mul_left_comm (2^i) 3] at h
    exact Nat.ModEq.mul_left_cancel' (by decide : 3≠0)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)
  exact ⟨z,by omega,f,construye (i:=0) (by omega) (by rw [show d-i=j by omega];exact e)⟩

end CodexBCorreccion

#print axioms CodexBCorreccion.ajusta
#print axioms CodexBCorreccion.ultimo

