import CodexBAvocetasProlongacion

/- Codex B · R631 · Avocetas. Dos copias a escalas coprimas convierten cualquier lista fija de diferencias binarias en un periodo acotado. -/
namespace CodexBAvocetasRitmo
open CodexBAvocetasDiferencias CodexBAvocetasProlongacion

def Ritmo (f : Fila) (a : ℕ) := ∀ i, f (i+a)=f i

def plazo : List ℕ → ℕ
  | [] => 1
  | a::l => 2*a*plazo l

variable {a b X Y N : ℕ} {l : List ℕ} {f : Fila}

theorem positivo (v : Positiva l) : 0<plazo l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have h := v a (by simp)
    have u := ih (fun k q=>v k (by simp [q]))
    rw [plazo]; exact Nat.mul_pos (by omega) u

theorem multiplo (h : Ritmo f a) (n : ℕ) : Ritmo f (a*n) := by
  intro i
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,←add_assoc,h _,ih]

theorem cambia (h : Ritmo (dif b f) a) : Ritmo (dif a f) b := by
  intro i
  apply (nula_iff ..).mp
  change dif b (dif a f) i = false
  rw [conmutan]
  exact (nula_iff ..).mpr (h i)

theorem doble (h : Ritmo (dif a f) a) : Ritmo f (a+a) := by
  intro i
  have u := h i
  unfold dif at u
  rw [Bool.xor_comm (f (i+a)) (f i),Bool.xor_left_inj,add_assoc] at u
  exact u

theorem periodica (X : ℕ) (l : List ℕ) (h : Ley (por X l) f) :
    Ritmo f (X*plazo l) := by
  induction l generalizing f with
  | nil =>
    intro i
    exact (h _).trans (h i).symm
  | cons a l ih =>
    have u : Ritmo (dif (X*a) f) (X*plazo l) := ih h
    have w := multiplo (cambia (multiplo (cambia u) (plazo l))) a
    rw [show X*plazo l*a=X*a*plazo l by ring] at w
    rw [plazo,show X*(2*a*plazo l)=X*a*plazo l+X*a*plazo l by ring]
    exact doble w

theorem resta (h : Ritmo f a) (g : Ritmo f b) (u : a≤b) : Ritmo f (b-a) := by
  intro i
  rw [←h (i+(b-a)),add_assoc,Nat.sub_add_cancel u,g _]

theorem mcd {a b : ℕ} (h : Ritmo f a) (g : Ritmo f b) : Ritmo f (a.gcd b) := by
  by_cases u : a=0
  · simpa only [u,Nat.gcd_zero_left] using g
  by_cases v : b=0
  · simpa only [v,Nat.gcd_zero_right] using h
  rcases le_total a b with t|t
  · rw [←Nat.gcd_sub_self_right t]
    exact mcd h (resta h g t)
  rw [Nat.gcd_comm,←Nat.gcd_sub_self_right t]
  exact mcd g (resta g h t)
termination_by a+b
decreasing_by all_goals omega

theorem periodo_local (v : Positiva l) (u : 0<X) (c : X.Coprime Y)
    (h : Nula (por X l) f N) (g : Nula (por Y l) f N)
    (b : X*l.sum+Y*l.sum≤N) :
    ∀ i, i+plazo l<N → f (i+plazo l)=f i := by
  rw [←suma_por,←suma_por] at b
  obtain ⟨z,m,n,e⟩ := comun (positiva_por u v) h g b
  have t := mcd (periodica X l m) (periodica Y l n)
  rw [Nat.gcd_mul_right,c.gcd_eq_one,one_mul] at t
  intro i k
  rw [←e _ k, ←e i (by omega),t _]

end CodexBAvocetasRitmo
#print axioms CodexBAvocetasRitmo.positivo
#print axioms CodexBAvocetasRitmo.multiplo
#print axioms CodexBAvocetasRitmo.cambia
#print axioms CodexBAvocetasRitmo.doble
#print axioms CodexBAvocetasRitmo.periodica
#print axioms CodexBAvocetasRitmo.resta
#print axioms CodexBAvocetasRitmo.mcd
#print axioms CodexBAvocetasRitmo.periodo_local
