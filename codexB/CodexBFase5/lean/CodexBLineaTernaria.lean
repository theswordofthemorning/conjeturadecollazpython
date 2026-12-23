import CodexBCicloTernario

/- Codex B · Al pasar del módulo u=3^(k+1) a su cuadrado,
   los saltos múltiplos de la longitud de vuelta dan progresiones
   aritméticas. Dos ensayos bastan para certificar toda una recta. -/
namespace CodexBLineaTernaria
open CodexBVentanaTernaria
variable {x y A B i j p q c k m u n : ℕ}

theorem doble (h : p ≡ 1 [MOD u]) (t : 1<u) :
    p*p+1 ≡ 2*p [MOD u*u] := by
  have f : p%u=1 := Eq.trans h (Nat.mod_eq_of_lt t)
  obtain ⟨r,e⟩ : ∃ r, p=1+u*r :=
    ⟨p/u,by have z := Nat.mod_add_div p u;rw [f] at z;exact z.symm⟩
  rw [e,show (1+u*r)*(1+u*r)+1=2*(1+u*r)+u*u*(r*r) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem base (h : largo k∣A) : 2^A ≡ 1 [MOD 3^(k+1)] := by
  obtain ⟨r,rfl⟩ := h
  rw [pow_mul]
  simpa only [one_pow] using (periodo k).pow r

theorem paso (h : largo k∣A) (i : ℕ) :
    2^(i+A+A)+2^i ≡ 2*2^(i+A) [MOD 3^(k+1)*3^(k+1)] := by
  have e := (doble (base h) (Nat.one_lt_pow (by omega : k+1≠0) (by decide : 1<3))).mul_left (2^i)
  rw [pow_add 2 (i+A) A,pow_add 2 i A,mul_assoc (2^i),mul_left_comm 2 (2^i)]
  simpa only [mul_add,mul_one] using e

def Par (m c i j : ℕ) := 3*2^i+2^j ≡ c [MOD m]

theorem avanza (a : largo k∣A) (b : largo k∣B)
    (p : Par (3^(k+1)*3^(k+1)) c i j)
    (q : Par (3^(k+1)*3^(k+1)) c (i+A) (j+B)) :
    Par (3^(k+1)*3^(k+1)) c (i+A+A) (j+B+B) := by
  have h := ((paso a i).mul_left 3).add (paso b j)
  rw [mul_add,add_add_add_comm,mul_left_comm 3 2,←mul_add] at h
  unfold Par at p q ⊢
  have e := h.trans (q.mul_left 2)
  rw [two_mul c] at e
  exact Nat.ModEq.add_right_cancel p e

theorem linea (a : largo k∣A) (b : largo k∣B)
    (p : Par (3^(k+1)*3^(k+1)) c i j)
    (q : Par (3^(k+1)*3^(k+1)) c (i+A) (j+B)) (n : ℕ) :
    Par (3^(k+1)*3^(k+1)) c (i+A*n) (j+B*n) := by
  suffices t : Par (3^(k+1)*3^(k+1)) c (i+A*n) (j+B*n) ∧
      Par (3^(k+1)*3^(k+1)) c (i+A*n+A) (j+B*n+B) from t.1
  induction n with
  | zero => simpa using And.intro p q
  | succ n h =>
    rw [mul_add,mul_add,mul_one,mul_one,←add_assoc,←add_assoc j]
    exact ⟨h.2,avanza a b h.1 h.2⟩

end CodexBLineaTernaria

#print axioms CodexBLineaTernaria.paso
#print axioms CodexBLineaTernaria.linea

