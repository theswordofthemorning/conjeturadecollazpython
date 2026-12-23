import CodexBPasoTernario

/- Codex B · Las potencias de dos en una vuelta completa módulo
   3^(k+1). Se combina el ajuste ternario con la longitud explícita
   y con la obstrucción de cardinalidad para una vuelta más corta. -/
namespace CodexBVentanaTernaria
open Finset
variable {k a b d r i n : ℕ}

def largo (k : ℕ) := 2*3^k

theorem periodo (k : ℕ) : 2^(largo k) ≡ 1 [MOD 3^(k+1)] := by
  induction k with
  | zero => decide
  | succ k h =>
    have g : (2^(largo k))%3^(k+1)=1 := by
      have v : 1<3^(k+1) := Nat.one_lt_pow (by omega) (by decide)
      exact Eq.trans h (Nat.mod_eq_of_lt v)
    obtain ⟨t,f⟩ : ∃ t, 2^(largo k)=1+3^(k+1)*t :=
      ⟨2^(largo k)/3^(k+1),by have a := Nat.mod_add_div (2^(largo k)) (3^(k+1));rw [g] at a;exact a.symm⟩
    have e : 2^(largo (k+1))=1+3^(k+1+1)*(t+3^(k+1)*t^2+3^(k+1)*3^k*t^3) := by
      rw [show largo (k+1)=largo k*3 by unfold largo;ring,pow_mul,f]
      ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _

theorem recorta (i k : ℕ) : 2^(i%largo k) ≡ 2^i [MOD 3^(k+1)] := by
  have u := ((periodo k).pow (i/largo k)).mul_left (2^(i%largo k))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at u
  exact u.symm

theorem potencia (h : a%3≠0) (k : ℕ) : ∃ i<largo k, 2^i ≡ a [MOD 3^(k+1)] := by
  obtain ⟨i,v,_,e⟩ := CodexBPasoTernario.ajusta h (by decide : 1%3≠0) 0 (k+1)
  rw [mul_one] at e
  refine ⟨_,Nat.mod_lt i (by unfold largo;positivity),(recorta i k).trans ?_⟩
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

theorem colocado (h : b%3≠0) (r k : ℕ) :
    ∃ i<largo k, 2^i+3*r ≡ b [MOD 3^(k+1)] := by
  have f : 3*(3^k-r%3^k)+3*(r%3^k)=3^(k+1) := by
    rw [←mul_add,Nat.sub_add_cancel (Nat.mod_lt _ (by positivity)).le,pow_succ']
  obtain ⟨i,t,e⟩ := potencia (show (b+3*(3^k-r%3^k))%3≠0 by omega) k
  have g : 3*r ≡ 3*(r%3^k) [MOD 3^(k+1)] := by
    rw [pow_succ']
    exact Nat.ModEq.mul_left' 3 (show r ≡ r%3^k [MOD 3^k] from (Nat.mod_mod _ _).symm)
  refine ⟨_,t,(e.add g).trans ?_⟩
  rw [add_assoc,f]
  exact Nat.add_mod_right _ _

end CodexBVentanaTernaria

#print axioms CodexBVentanaTernaria.periodo
#print axioms CodexBVentanaTernaria.potencia
#print axioms CodexBVentanaTernaria.colocado

