/-
  Atajo T. Cada igualdad final compara dos relojes de T que pueden diferir.
  La elección aritmética de n y m, su orden y las densidades se prueban en
  METODOS_PARA_X.md. Se usa Nat con las ecuaciones n+g para evitar truncar.
-/
namespace Salidas
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def iterar : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iterar n (T x)

theorem paso {x : Nat} (y : Nat)
    (h : x = 2*y ∨ (x % 2 = 1 ∧ 3*x+1 = 2*y)) : T x = y := by
  unfold T
  split <;> omega

theorem vuelta17 (n q : Nat) (h : n+17 = 2048*q) :
    iterar 11 n + 17 = 2187*q := by
  rw [iterar, paso (3072*q-25) (by omega)]
  rw [iterar, paso (4608*q-37) (by omega)]
  rw [iterar, paso (6912*q-55) (by omega)]
  rw [iterar, paso (10368*q-82) (by omega)]
  rw [iterar, paso (5184*q-41) (by omega)]
  rw [iterar, paso (7776*q-61) (by omega)]
  rw [iterar, paso (11664*q-91) (by omega)]
  rw [iterar, paso (17496*q-136) (by omega)]
  rw [iterar, paso (8748*q-68) (by omega)]
  rw [iterar, paso (4374*q-34) (by omega)]
  rw [iterar, paso (2187*q-17) (by omega)]
  rw [iterar]
  omega

theorem vuelta5 (n q : Nat) (h : n+5 = 8*q) :
    iterar 3 n + 5 = 9*q := by
  rw [iterar, paso (12*q-7) (by omega)]
  rw [iterar, paso (18*q-10) (by omega)]
  rw [iterar, paso (9*q-5) (by omega), iterar]
  omega

theorem vuelta1 (n q : Nat) (h : n+1 = 2*q) :
    iterar 1 n + 1 = 3*q := by
  rw [iterar, paso (3*q-1) (by omega), iterar]
  omega

theorem abrir (k n : Nat) : iterar (k+1) n = iterar k (T n) := rfl

theorem sumar (a b n : Nat) : iterar (a+b) n = iterar b (iterar a n) := by
  induction a generalizing n with
  | zero => simp [iterar]
  | succ a ih => rw [Nat.succ_add, iterar, abrir a, ih]

theorem repetir {l g A B : Nat}
    (vuelta : ∀ n q, n+g = A*q → iterar l n + g = B*q)
    (r n q : Nat) (h : n+g = A^r*q) :
    iterar (l*r) n + g = B^r*q := by
  induction r generalizing n q with
  | zero => simpa [iterar] using h
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at h
    have hx := ih n (A*q) h
    rw [← Nat.mul_assoc, Nat.mul_comm (B^r) A, Nat.mul_assoc] at hx
    rw [Nat.mul_succ, sumar, vuelta _ _ hx, Nat.pow_succ', Nat.mul_assoc]

theorem reunion1 (r n m q : Nat) (hn : n+1 = 2^(r+1)*q)
    (hm : m+1 = 2^r*q) (hz : 3^r*q % 4 = 3) :
    iterar (r+1+2) n = iterar (r+2) m := by
  have a := repetir vuelta1 (r+1) n q hn
  have b := repetir vuelta1 r m q hm
  rw [Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at a
  rw [Nat.one_mul] at b
  rw [sumar, sumar r 2]
  generalize 3^r*q = z at *
  rw [iterar, paso (6*(z/4)+4) (by omega), iterar, paso (3*(z/4)+2) (by omega)]
  rw [abrir 1, paso (2*(z/4)+1) (by omega), abrir 0, paso (3*(z/4)+2) (by omega)]

theorem cita (u : Nat) (hu : u % 2 = 1) :
    iterar 3 (4*u) = iterar 3 (4*u+1) := by
  rw [iterar, paso (2*u) (by omega), iterar, paso u (by omega)]
  rw [abrir 2, paso (6*u+2) (by omega), abrir 1, paso (3*u+1) (by omega)]
  rw [iterar, paso ((3*u+1)/2) (by omega), abrir 0, paso ((3*u+1)/2) (by omega)]

theorem reunion5 (r n m q u : Nat) (hn : n+5 = 8^r*q) (hm : m+1 = 2^(2*r)*q)
    (hs : 9^r*q = 16*u+5) (hu : u % 2 = 1) :
    iterar (3*r+5) n = iterar (2*r+5) m := by
  have a := repetir vuelta5 r n q hn
  have b := repetir vuelta1 (2*r) m q hm
  rw [Nat.one_mul, Nat.pow_mul] at b
  change iterar (2*r) m + 1 = 9^r*q at b
  rw [sumar, sumar (2*r) 5]
  rw [iterar, paso (8*u) (by omega), iterar, paso (4*u) (by omega)]
  rw [abrir 4, paso (8*u+2) (by omega), abrir 3, paso (4*u+1) (by omega)]
  exact cita u hu

theorem reunion17 (r n m q u : Nat) (hn : n+17 = 2048^r*q) (hm : m+1 = 2^(7*r)*q)
    (hs : 2187^r*q = 64*u+17) (hu : u % 2 = 1) :
    iterar (11*r+7) n = iterar (7*r+7) m := by
  have a := repetir vuelta17 r n q hn
  have b := repetir vuelta1 (7*r) m q hm
  rw [Nat.one_mul, Nat.pow_mul] at b
  change iterar (7*r) m + 1 = 2187^r*q at b
  rw [sumar, sumar (7*r) 7]
  rw [iterar, paso (32*u) (by omega), iterar, paso (16*u) (by omega)]
  rw [abrir 4, paso (8*u) (by omega), abrir 3, paso (4*u) (by omega)]
  rw [abrir 6, paso (32*u+8) (by omega), abrir 5, paso (16*u+4) (by omega)]
  rw [abrir 4, paso (8*u+2) (by omega), abrir 3, paso (4*u+1) (by omega)]
  exact cita u hu

end Salidas

#print axioms Salidas.reunion1
#print axioms Salidas.reunion5
#print axioms Salidas.reunion17
