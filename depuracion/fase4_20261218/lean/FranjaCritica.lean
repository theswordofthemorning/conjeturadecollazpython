import CorreccionMedia

/- Se construyen los exponentes recorriendo la rama en sentido
   inverso, desde el destino. Solo se usan 1 y 2. -/
namespace FranjaCritica

def escala : ℕ → ℕ
  | 0 => 0
  | i+1 => escala i + if 2 * 2^escala i < 3^(i+1) then 2 else 1

def salto (i : ℕ) := if 2 * 2^escala i < 3^(i+1) then 2 else 1

theorem alternativas (i : ℕ) : salto i = 1 ∨ salto i = 2 := by
  unfold salto
  split <;> simp

theorem avanza (i : ℕ) : escala (i+1) = escala i + salto i := rfl

theorem franja (i : ℕ) : 3^i ≤ 2^escala i ∧ 2^escala i < 2*3^i := by
  induction i with
  | zero => decide
  | succ i h =>
    rw [avanza,pow_add 2,salto]
    by_cases c : 2 * 2^escala i < 3^(i+1)
    · rw [ite_eq_left c]
      rw [pow_succ 3] at c ⊢
      change _ ≤ 2^escala i * 4 ∧ 2^escala i * 4 < _
      omega
    · rw [ite_eq_right c]
      rw [pow_succ 3] at c ⊢
      change _ ≤ 2^escala i * 2 ∧ 2^escala i * 2 < _
      omega

theorem estricta {i : ℕ} (h : 0 < i) : 3^i < 2^escala i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt h)
  have e : 3^(i+1)%2=1 := by norm_num [Nat.pow_mod]
  have b := (franja (i+1)).1
  have c : 2^escala (i+1)%2=0 := by
    rw [avanza,pow_add]
    rcases alternativas i with v|v <;> rw [v] <;> simp only [show 2^2=4 by decide,pow_one] <;> omega
  exact lt_of_le_of_ne b (fun g => by rw [g,c] at e;contradiction)

def unos : ℕ → ℕ
  | 0 => 0
  | i+1 => unos i + (if salto i = 1 then 1 else 0)

theorem balance (i : ℕ) : unos i + escala i = 2*i := by
  induction i with
  | zero => decide
  | succ i h =>
    rw [unos,avanza]
    rcases alternativas i with c|c <;> rw [c] <;> norm_num <;> omega

theorem umbral {i : ℕ} (h : 0 < i) :
    3^i * 2^unos i < 4^i ∧ 4^i < 2 * (3^i * 2^unos i) := by
  have d : 4^i = 2^escala i * 2^unos i := by
    rw [←pow_add,add_comm,balance,pow_mul]
    rfl
  rw [d,←mul_assoc]
  exact ⟨Nat.mul_lt_mul_of_pos_right (estricta h) (by positivity),
    Nat.mul_lt_mul_of_pos_right (franja i).2 (by positivity)⟩

structure Rama (k : ℕ) (x : ℕ → ℕ) : Prop where
  impar : ∀ i≤k, x i % 2 = 1
  enlace : ∀ i<k, 3*x (i+1)+1 = 2^salto i * x i

def traslado (x : ℕ → ℕ) (k d i : ℕ) :=
  x i + 2 * 2^escala i * (3^(k-i)*d)

variable {x : ℕ → ℕ} {k i : ℕ}

theorem mover (r : Rama k x) (d : ℕ) : Rama k (traslado x k d) := by
  constructor
  · intro i hi
    rw [traslado,mul_assoc,←mul_assoc]
    have := r.impar i hi
    rw [mul_assoc 2]
    omega
  · intro i hi
    have e : 3^(k-i) = 3*3^(k-(i+1)) := by
      have t : k-i=k-(i+1)+1 := by omega
      rw [t,pow_succ']
    rw [traslado,traslado,avanza,pow_add,e]
    calc
      _ = 3*x (i+1)+1+3*(2*(2^escala i*2^salto i)*(3^(k-(i+1))*d)) := by ring
      _ = _ := by rw [r.enlace i hi]; ring

theorem inicio (x : ℕ → ℕ) (k d : ℕ) :
    traslado x k d 0 = x 0 + 2 * 3^k * d := by
  simp only [traslado,escala,pow_zero,Nat.sub_zero]
  ring

theorem siguiente (x : ℕ → ℕ) (k : ℕ) :
    ∃ d<3, ∃ u, u%2=1 ∧ 3*u+1=2^salto k * traslado x k d k := by
  have e : 2^(escala (k+1)+1)%3≠0 := by
    intro h
    have a := (show Nat.Coprime 2 3 by decide).pow_left (escala (k+1)+1)
    have f := a.symm
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,h] at f
    simp at f
  obtain ⟨d,hd,g,_⟩ := CuentaRamas.cifra (2^salto k*x k+1) e
  let z := 2^salto k * traslado x k d k
  have u : z+1 = 2^salto k*x k+1+2^(escala (k+1)+1)*d := by
    unfold z
    rw [traslado,Nat.sub_self,pow_zero,pow_succ,avanza,pow_add]
    ring
  rw [←u] at g
  have p : z%2=0 := by
    unfold z
    rcases alternativas k with t|t <;> rw [t] <;> simp only [show 2^2=4 by decide,pow_one] <;> omega
  refine ⟨d,hd,(z-1)/3,by omega,?_⟩
  change _=z
  omega

theorem existe (k : ℕ) : ∃ x, Rama k x ∧ x 0 < 2*3^k := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,⟨fun _ _ => rfl,fun _ h => by omega⟩,by decide⟩
  | succ k h =>
    obtain ⟨x,r,l⟩ := h
    obtain ⟨d,hd,u,p,a⟩ := siguiente x k
    let y := traslado x k d
    have b := mover r d
    let z := fun i => if i=k+1 then u else y i
    have c (i : ℕ) (hi : i≤k) : z i = y i := ite_eq_right (by omega)
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · intro i hi
      by_cases v : i=k+1
      · simpa [z,v] using p
      · rw [c i (by omega)]
        exact b.impar i (by omega)
    · intro i hi
      rw [c i (by omega)]
      by_cases v : i=k
      · subst i
        simpa [z,y] using a
      · rw [c (i+1) (by omega)]
        exact b.enlace i (by omega)
    · rw [c 0 (by omega)]
      unfold y
      rw [inicio,pow_succ]
      have v := Nat.mul_le_mul_left (2*3^k) (show d ≤ 2 by omega)
      omega

end FranjaCritica

#print axioms FranjaCritica.franja
#print axioms FranjaCritica.umbral
#print axioms FranjaCritica.mover
#print axioms FranjaCritica.existe
