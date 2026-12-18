/- Reserva ternaria de la primera hoja. La comprobación finita se reduce
   en el núcleo. La frontera de primeras entradas usa pesos 1/4 y 3/4. -/
namespace ReservaLectores

def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

def visita (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => visita (T x) i

def peso (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => x%2 + peso (T x) i

def pasa : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m+1, b, z =>
    if z ≤ 2 then true else
    if z%2=0 then pasa m b (z/2)
    else if b=0 then false else pasa m (b-1) ((3*z+1)/2)

def bloque : Nat → Nat → Bool
  | 0, a => pasa 151 87 (2*a+1)
  | n+1, a => bloque n a && bloque n (a+2^n)

set_option maxHeartbeats 25000000 in
theorem finito : bloque 11 0 = true := by decide +kernel

theorem impar {a i n : Nat} (g : bloque n a=true)
    (b : a≤i) (c : i<a+2^n) : pasa 151 87 (2*i+1) = true := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.pow_zero] at c
    have e : i=a := by omega
    exact e.symm ▸ g
  | succ n ih =>
    simp only [bloque, Bool.and_eq_true] at g
    rw [Nat.pow_succ] at c
    by_cases h : i<a+2^n
    · exact ih g.1 b h
    exact ih g.2 (by omega) (by omega)

theorem bajo {z : Nat} (g : z≤2) (d : Nat) : visita z d≤2 := by
  induction d generalizing z with
  | zero => exact g
  | succ d ih =>
    rw [visita]
    apply ih
    unfold T
    split <;> omega

theorem acota {z k b : Nat} (h : pasa k b z = true)
    {d : Nat} (g : 20≤visita z d) : peso z d≤b := by
  induction d generalizing z k b with
  | zero => simp [peso]
  | succ d ih =>
    have u : ¬z≤2 := fun r => by have := bajo r (d+1); omega
    cases k with
    | zero => simp [pasa] at h
    | succ k =>
      rw [pasa,if_neg u] at h
      rw [visita] at g
      rw [peso]
      unfold T at g ⊢
      split at h
      · rename_i p
        rw [if_pos p] at g ⊢
        have := ih h g
        omega
      · rename_i p
        rw [if_neg p] at g ⊢
        split at h
        · contradiction
        have := ih h g
        omega

theorem pequeno (z d : Nat) (b : z≤4096) (g : 20≤visita z d) :
    peso z d ≤ 87 := by
  induction d generalizing z with
  | zero => simp [peso]
  | succ d ih =>
    by_cases p : z%2=0
    · rw [visita] at g
      rw [peso,p,Nat.zero_add]
      apply ih _ _ g
      unfold T
      rw [if_pos p]
      omega
    have h := impar (i:=z/2) finito (by omega) (by change z/2 < 2048; omega)
    rw [show 2*(z/2)+1=z by omega] at h
    exact acota h g

inductive Corte where
  | vacio
  | entrada
  | ramas (par impar : Corte)

-- Numerador del peso sobre 4^n, truncando después de n letras.
def suma : Nat → Corte → Nat
  | n, .entrada => 4^n
  | _, .vacio => 0
  | 0, .ramas _ _ => 0
  | n+1, .ramas p i => suma n p + 3*suma n i

theorem masa (c : Corte) (n : Nat) : suma n c ≤ 4^n := by
  induction n generalizing c with
  | zero => cases c <;> simp [suma]
  | succ n ih =>
    cases c with
    | vacio => simp [suma]
    | entrada => simp [suma]
    | ramas p i =>
      rw [suma,Nat.pow_succ]
      have := ih p
      have := ih i
      omega

theorem entero (a b : Nat) (p : 0<a)
    (h : b=2*a ∨ 3*b+1=2*a) : 0<b ∧ T b=a := by
  unfold T
  split <;> omega

theorem frontera : 21*2^155 < 4096*3^93 ∧
    384*3^93 < 2^156 ∧ 2*42*33^2 < 16^2*384 ∧
    16*163 < 81*33 := by decide +kernel

#print axioms finito
#print axioms pequeno
#print axioms masa
#print axioms entero
#print axioms frontera
end ReservaLectores
