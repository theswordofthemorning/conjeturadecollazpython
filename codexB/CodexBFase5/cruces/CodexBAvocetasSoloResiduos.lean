import CodexBAvocetasUnCandidato

/- Codex B · R725 · Avocetas. Se avanza multiplicando un resto por tres. Una escala pequeña del mismo resto evita construir 3^w para cada peso. -/
namespace CodexBAvocetasSoloResiduos
open CodexBAvocetasRestosDeUnaRecta (comienzo)
open CodexBAvocetasLaRectaDelEncuentro (modulo rango)
open CodexBAvocetasUnCandidato (prueba correcto Lee cambia)

def representante (a m u : ℕ) := a+(m-a%m)+u
def busca (m : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => false
  | l+1,u => f u || busca m f l (3*u%m)

def examina (n C M p q r : ℕ) :=
  let a := 3^comienzo n M
  let m := modulo n r
  busca m (fun u=>prueba n C M p q r (representante a m u)) m (a%m)

variable {n C M p q r w a m x : ℕ}

theorem vale (l : 0<m) (a x : ℕ) :
    a≤representante a m (x%m) ∧ representante a m (x%m)<a+2*m ∧
    representante a m (x%m) ≡ x [MOD m] := by
  have h := Nat.mod_lt a l
  have u := Nat.mod_lt x l
  unfold representante
  refine ⟨by omega,by omega,?_⟩
  have e : a+(m-a%m)=m*(a/m+1) := by
    rw [Nat.mul_succ]
    have b := Nat.mod_add_div a m
    omega
  unfold Nat.ModEq
  rw [e,add_comm,Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem busca_iff (m : ℕ) (f : ℕ → Bool) (k w : ℕ) :
    busca m f k (3^w%m)=true ↔ ∃ j<k, f (3^(w+j)%m)=true := by
  induction k generalizing w with
  | zero => simp [busca]
  | succ k ih =>
    have e : 3*(3^w%m)%m=3^(w+1)%m := by rw [pow_succ',Nat.mul_mod_mod]
    rw [busca,Bool.or_eq_true,e,ih]
    constructor
    · rintro (g|⟨j,l,t⟩)
      · exact ⟨0,by omega,g⟩
      exact ⟨j+1,by omega,by rw [show w+(j+1)=w+1+j by omega];exact t⟩
    rintro ⟨j,l,t⟩
    cases j with
    | zero => exact Or.inl t
    | succ j => exact Or.inr ⟨j,by omega,by rw [show w+1+j=w+(j+1) by omega];exact t⟩

theorem una (l : 0<n) (b : 3∣C) (g : comienzo n M≤w) (p q r : ℕ) :
    prueba n C M p q r (representante (3^comienzo n M) (modulo n r) (3^w%modulo n r))=true ↔
    Lee n C M p q r (3^w) := by
  obtain ⟨a,_,f⟩ := vale (rango l r).1 (3^comienzo n M) (3^w)
  have u := Nat.pow_le_pow_right (by decide : 0<3) g
  rw [correcto l]
  exact ⟨cambia l b a u f,cambia l b u a f.symm⟩

end CodexBAvocetasSoloResiduos
#print axioms CodexBAvocetasSoloResiduos.vale
#print axioms CodexBAvocetasSoloResiduos.busca_iff
#print axioms CodexBAvocetasSoloResiduos.una
