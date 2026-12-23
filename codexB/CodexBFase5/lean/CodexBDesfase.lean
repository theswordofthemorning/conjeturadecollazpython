import CodexBDistancia

/- Codex B · Con pesos distintos, la rama de mayor peso no es
   múltiplo de tres. La diferencia de las alturas ajustadas es
   distinta de cero y se parte por dos mientras coincidan los bits. -/
namespace CodexBDesfase
open Salidas Reinicios CodexBMismoPaso CodexBDistancia
variable {p q e x y t : ℕ}

def distancia (x y : ℕ) := (x-y)+(y-x)

theorem igual_paridad (x p t : ℕ) : (x+3^p*t)%2=(x+t)%2 := by
  rw [Nat.add_mod,Nat.mul_mod,impar,one_mul]
  omega

theorem conserva (v : y%3≠0) (h : 0<q) (g : 2*x=y+3^q*t) : x%3≠0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [pow_succ',mul_assoc] at g
  omega

theorem reduce (f : ∀ x y, y%3≠0 → Afin (p+1) (p+1+e) x y) (v : y%3≠0) :
    Afin p (p+1+e) x y := by
  generalize h : distancia (3^(e+1)*x) y=d
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
  let t := y%2
  have a : (y+3^(p+1+e)*t)%2=0 := by rw [igual_paridad];unfold t;omega
  obtain ⟨b,w⟩ := par a
  have g := conserva v (by omega : 0<p+1+e) b
  apply antes 1 t
  rw [w,add_zero]
  by_cases u : (x+3^p*t)%2=0
  · obtain ⟨r,k⟩ := par u
    have z := congrArg (3^(e+1)*·) r
    have l : 2*(3^(e+1)*iterar 1 (x+3^p*t))=3^(e+1)*x+3^(p+1+e)*t := by
      rw [show 2*(3^(e+1)*iterar 1 (x+3^p*t))=3^(e+1)*(2*iterar 1 (x+3^p*t)) by ring,z,
        show p+1+e=e+1+p by omega,pow_add 3 (e+1)]
      ring
    have m : 3^(e+1)*x≠y := by rw [pow_succ',mul_assoc];omega
    rw [k,add_zero]
    refine ih _ ?_ g rfl
    unfold distancia at *
    omega
  have k : peso 1 (x+3^p*t)=1 := by rw [peso,peso];omega
  rw [k]
  exact f _ _ g

theorem niveles (p e x y : ℕ) (v : y%3≠0) : Afin p (p+e) x y := by
  induction e generalizing p x y with
  | zero => exact ambos _ _ _
  | succ e ih =>
    rw [show p+(e+1)=p+1+e by omega]
    exact reduce (fun _ _ r=>ih _ _ _ r) v

theorem cualquier (a : 0<p → x%3≠0) (b : 0<q → y%3≠0) : Afin p q x y := by
  rcases lt_trichotomy p q with h|h|h
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h.le
    exact niveles _ _ _ _ (b (by omega))
  · subst q;exact ambos _ _ _
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h.le
  exact permuta (niveles _ _ _ _ (a (by omega)))

end CodexBDesfase

#print axioms CodexBDesfase.reduce
#print axioms CodexBDesfase.cualquier

