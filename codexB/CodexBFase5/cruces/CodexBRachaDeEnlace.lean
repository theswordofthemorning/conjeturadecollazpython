import CodexBTramosAltos

/- Codex B · Una sola igualdad de enteros certifica la racha
   de impares, todos sus puntos altos y sus clases módulo 3 y 9. -/
namespace CodexBRachaDeEnlace
open IgualdadIdentitaria CodexBTramosAltos CodexBBrazosAfines
attribute [local irreducible] camino
variable {x y z m n i : ℕ}

def Racha (n x y : ℕ) := 3^n*(x+1)=2^n*(y+1)

theorem saca (g : Racha (n+1) x y) :
    x%2=1 ∧ Racha n ((3*x+1)/2) y := by
  have a : 2∣3^(n+1)*(x+1) := by rw [g,pow_succ,mul_right_comm];exact dvd_mul_left _ _
  have co : Nat.Coprime 2 (3^(n+1)) := Nat.Coprime.pow_right _ (by decide)
  have b := co.dvd_of_dvd_mul_left a
  refine ⟨by omega,?_⟩
  rw [Racha]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  calc
    _ = 3^n*(2*((3*x+1)/2+1)) := by ring
    _ = 3^(n+1)*(x+1) := by rw [show 2*((3*x+1)/2+1)=3*(x+1) by omega,pow_succ];ring
    _ = _ := by rw [g,pow_succ' 2,mul_assoc]

theorem dos (t : x%2=1) :
    Alto x ((3*x+1)/2) 2 ∧ Tope x 2 (2*((3*x+1)/2)) := by
  have p : camino 1 x=3*x+1 := by rw [camino_mas_uno,camino,paso_impar t]
  have q : camino 2 x=(3*x+1)/2 := by
    rw [camino_mas_uno,p,paso_par (by omega)]
  refine ⟨⟨q,?_⟩,?_⟩
  · intro i hi h
    interval_cases i <;> omega
  intro i h
  interval_cases i
  · rw [camino];omega
  · omega
  omega

theorem avanza (g : Racha n x y) :
    Alto x y (2*n) ∧ Tope x (2*n) (2*y) ∧ x≤y := by
  induction n generalizing x with
  | zero =>
    have h : x=y := by simpa [Racha] using g
    subst y
    simp only [mul_zero]
    refine ⟨⟨by rw [camino],by omega⟩,?_,le_rfl⟩
    intro i hi
    rw [show i=0 by omega,camino];omega
  | succ n ih =>
    obtain ⟨o,v⟩ := saca g
    obtain ⟨a,b⟩ := dos o
    obtain ⟨p,q,r⟩ := ih v
    rw [Nat.mul_succ,add_comm]
    exact ⟨une a p,junta_tope a.1 (aumenta b (by omega)) q,by omega⟩

theorem evita (g : Racha n x y) (a : 3*x+1<z) (b : z%3=1) (c : z%9≠7) :
    ∀ i≤2*n, camino i x≠z := by
  have aux (k u : ℕ) (h : Racha k u y) (l : u%3=2 ∨ 3*u+1<z) :
      ∀ i≤2*k, camino i u≠z := by
    induction k generalizing u with
    | zero =>
      intro i hi
      rw [show i=0 by omega,camino];omega
    | succ k ih =>
      obtain ⟨o,v⟩ := saca h
      intro i hi
      rcases i with _|_|i
      · rw [camino];omega
      · rw [camino_mas_uno,camino,paso_impar o];omega
      rw [show i+1+1=2+i by omega,camino_suma,(dos o).1.1]
      exact ih _ v (.inl (by omega)) _ (by omega)
  exact aux n x g (.inr a)

theorem pares (x n : ℕ) (h : i≤n) : camino i (2^n*x)=2^(n-i)*x := by
  induction i generalizing n with
  | zero => rw [camino,Nat.sub_zero]
  | succ i ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [pow_succ',mul_assoc,inicio,paso_par (by omega),Nat.mul_div_cancel_left _ (by decide),
      ih n (by omega),Nat.succ_sub_succ]

theorem divisiones (x n : ℕ) :
    camino n (2^n*x)=x ∧ Tope (2^n*x) n (2^n*x) ∧
    ∀ i≤n, x≤camino i (2^n*x) := by
  refine ⟨by rw [pares _ _ le_rfl,Nat.sub_self,pow_zero,one_mul],?_,?_⟩
  · intro i l
    rw [pares _ _ l]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  intro i l
  rw [pares _ _ l]
  exact Nat.le_mul_of_pos_left _ (by positivity)

end CodexBRachaDeEnlace
#print axioms CodexBRachaDeEnlace.avanza
#print axioms CodexBRachaDeEnlace.evita
#print axioms CodexBRachaDeEnlace.divisiones
