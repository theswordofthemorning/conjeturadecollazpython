import CodexBAvocetasElMayorSaltoEnCadaPeso

/- Codex B · R1212 · Avocetas. En todo tramo de doce pesos, la suma de los doce cargos normalizados queda a lo sumo en doce. -/
namespace CodexBAvocetasDoceCargosConsecutivos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElMayorSaltoEnCadaPeso (avanza salto cargo tramo antes)

def bloque : ℕ → ℕ → ℕ → ℕ
| _,_,0 => 0
| M,z,k+1 => z*3^k+bloque (3*M) (avanza M z) k

theorem suma (w k : ℕ) :
    cargo (w+k)=3^k*cargo w+bloque (3^w) (salto w) k := by
  induction k generalizing w with
  | zero => simp [bloque]
  | succ k ih =>
    rw [show w+(k+1)=w+1+k by omega,ih,cargo,salto,pow_succ 3 w,
      mul_comm (3^w) 3,bloque,pow_succ]
    ring

def verifica : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
| 0,_,_,A,_,_,U,v => decide (A*U≤12*3^12*v)
| k+1,m,b,A,L,q,U,v =>
  let S := A+b*3^k
  if 3*m*q≤b*L then verifica k (3*m) (2*b) S L q U v
  else if b*U≤3*m*v then verifica k (3*m) (4*b) S L q U v
  else verifica k (3*m) (4*b) S L q (3*m) b &&
       verifica k (3*m) (2*b) S (3*m) b U v

theorem exacta {a b c t z M : ℕ} (s : 0<t) (r : a*M≤t*z)
    (h : c*t≤b*a) : c*M≤b*z := by
  apply Nat.le_of_mul_le_mul_left _ s
  calc
    _ = c*t*M := by ring
    _ ≤ b*a*M := Nat.mul_le_mul_right _ h
    _ ≤ _ := by rw [mul_assoc,mul_left_comm t];exact Nat.mul_le_mul_left _ r

theorem estricta {a b c t z M : ℕ} (p : 0<b) (r : t*z<a*M)
    (h : b*a≤c*t) : b*z<c*M := by
  suffices h' : t*(b*z)<t*(c*M) from Nat.lt_of_mul_lt_mul_left h'
  calc
    _ = b*(t*z) := by ring
    _ < b*(a*M) := Nat.mul_lt_mul_of_pos_left r p
    _ ≤ _ := by rw [←mul_assoc,mul_left_comm t,←mul_assoc c t];exact Nat.mul_le_mul_right _ h

theorem correcto (s : 0<q) (t : 0<v) (p : 0<b) (l : L*M≤q*z) (u : v*z<U*M)
    (h : verifica k m b A L q U v=true) :
    A*z+bloque (m*M) (b*z) k≤12*3^12*M := by
  induction k generalizing m b A L q U v with
  | zero =>
    rw [verifica,decide_eq_true_eq] at h
    rw [bloque,add_zero]
    apply Nat.le_of_mul_le_mul_left _ t
    calc
      _ = A*(v*z) := by ring
      _ ≤ A*(U*M) := Nat.mul_le_mul_left A u.le
      _ ≤ _ := by rw [←mul_assoc,mul_left_comm v,←mul_assoc (12*3^12) v];exact Nat.mul_le_mul_right _ h
  | succ k ih =>
    rw [verifica] at h
    rw [bloque,←add_assoc,show A*z+b*z*3^k=(A+b*3^k)*z by ring,
      avanza,←mul_assoc 3 m M]
    by_cases a : 3*m*q≤b*L
    · rw [ite_eq_left a] at h
      rw [ite_eq_right (not_lt.mpr (exacta s l a)),←mul_assoc 2 b z]
      exact ih s t (by positivity) l u h
    rw [ite_eq_right a] at h
    by_cases c : b*U≤3*m*v
    · rw [ite_eq_left c] at h
      rw [ite_eq_left (estricta p u c),←mul_assoc 4 b z]
      exact ih s t (by positivity) l u h
    rw [ite_eq_right c,Bool.and_eq_true] at h
    split
    · next g =>
      rw [←mul_assoc 4 b z]
      exact ih s p (by positivity) l g h.1
    next g =>
      rw [←mul_assoc 2 b z]
      exact ih p t (by positivity) (not_lt.mp g) u h.2

theorem tabla : verifica 12 1 1 0 2 1 4 1=true := by decide +kernel

theorem doce (a : 2*M≤z) (b : z<4*M) :
    bloque M z 12≤12*3^12*M := by
  have h := correcto (M:=M) (z:=z) (by decide) (by decide) (by decide)
    (by simpa using a) (by simpa using b) tabla
  simpa only [zero_mul,one_mul,zero_add] using h

end CodexBAvocetasDoceCargosConsecutivos
#print axioms CodexBAvocetasDoceCargosConsecutivos.suma
#print axioms CodexBAvocetasDoceCargosConsecutivos.exacta
#print axioms CodexBAvocetasDoceCargosConsecutivos.estricta
#print axioms CodexBAvocetasDoceCargosConsecutivos.correcto
#print axioms CodexBAvocetasDoceCargosConsecutivos.tabla
#print axioms CodexBAvocetasDoceCargosConsecutivos.doce
