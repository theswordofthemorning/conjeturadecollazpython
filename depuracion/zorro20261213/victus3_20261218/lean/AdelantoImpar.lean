import FechaImpar
import SoporteImpar

/-! Exclusión simultánea. En las familias n+a*v, y+b*v la coordenada
original del parámetro es t+c*v. Se acepta una visita desde un menor sólo
cuando agota las k entradas impares y el parámetro pertenece a la lista. -/
namespace AdelantoImpar
open Salidas Reinicios FechaImpar
set_option maxHeartbeats 3000000

structure Soporte where
  p : Nat
  r : Nat
  s : Nat

def Admitido (z : Soporte) (v : Nat) := v%z.p=z.r ∨ v%z.p=z.s

abbrev Ensayo := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def impar (g : Ensayo) (k n a y b t c : Nat) : Bool :=
  if y%3=2 then g (k-1) n a ((2*y-1)/3) (2*(b/3)) t c else true

def trit (g : Ensayo) (k n a y b t c i : Nat) : Bool :=
  impar g k (n+a*i) (3*a) (y+b*i) (3*b) (t+c*i) (3*c)

def probar (z : Soporte) : Nat → Ensayo
  | 0,_,_,_,_,_,_,_ => false
  | f+1,k,n,a,y,b,t,c =>
    if 3^k*n<2^k*(y+1) ∧ 3^k*a≤2^k*b then true
    else if k=0 then decide ((n≤y ∧ a≤b) ∨
      (c%z.p=0 ∧ (t%z.p=z.r ∨ t%z.p=z.s)))
    else decide (n≤y ∧ a≤b) && probar z f k n a (2*y) (2*b) t c &&
      (if b%3=0 then impar (probar z f) k n a y b t c else
        trit (probar z f) k n a y b t c 0 &&
        trit (probar z f) k n a y b t c 1 &&
        trit (probar z f) k n a y b t c 2)

variable {k n a y b t c m j v f : Nat} {z : Soporte}

def Correcto (z : Soporte) (f : Nat) :=
  ∀ {k n a y b t c j v m : Nat}, probar z f k n a y b t c=true →
    m<n+a*v → peso j m≤k → iterar j m=y+b*v →
    peso j m=k ∧ Admitido z (t+c*v)

theorem impar_ok (ih : Correcto z f)
    (ok : impar (probar z f) k n a y b t c=true) (div3 : b%3=0)
    (mn : m<n+a*v) (p : peso (j+1) m ≤ k) (e : iterar (j+1) m = y+b*v)
    (w : iterar j m%2 ≠ 0) :
    peso (j+1) m=k ∧ Admitido z (t+c*v) := by
  rw [ultimo,T,if_neg w] at e
  rw [peso_ultimo] at p ⊢
  have div : 3*((b/3)*v)=b*v := by
    rw [← Nat.mul_assoc,show 3*(b/3)=b by omega]
  have rem : y%3=2 := by omega
  rw [impar, if_pos rem] at ok
  have t0 : iterar j m = (2*y-1)/3+2*(b/3)*v := by
    rw [Nat.mul_assoc]
    omega
  have u := ih ok mn (by omega : peso j m ≤ k-1) t0
  exact ⟨by omega,u.2⟩

theorem separar (n a v : Nat) :
    n+a*v=n+a*(v%3)+3*a*(v/3) := by
  rw [Nat.mul_comm 3, Nat.mul_assoc a, Nat.add_assoc, ← Nat.mul_add,
      Nat.mod_add_div]

theorem correcto (z : Soporte) (f : Nat) : Correcto z f := by
  induction f with
  | zero =>
    intro k n a y b t c j v m ok
    simp [probar] at ok
  | succ f ih =>
    intro k n a y b t c j v m ok mn p e
    rw [probar] at ok
    split at ok
    · rename_i final
      have u := cota_cupo (n:=m) p
      have h := Nat.mul_le_mul_right v final.2
      rw [e, Nat.add_right_comm y, Nat.mul_add, ← Nat.mul_assoc (2^k) b] at u
      have w := final.1
      have r := Nat.mul_le_mul_left (3^k) (by omega : m+1 ≤ n+a*v)
      rw [Nat.mul_add _ n, ← Nat.mul_assoc (3^k) a] at r
      omega
    split at ok
    · rename_i cero
      rw [decide_eq_true_eq] at ok
      rcases ok with seguro|hecho
      · have u := visita_mitad (l:=j) (m:=m) (by omega)
        have h := Nat.mul_le_mul_right v seguro.2
        omega
      refine ⟨by omega,?_⟩
      unfold Admitido
      rw [SoporteImpar.alzar_resto (Nat.dvd_of_mod_eq_zero hecho.1)]
      exact hecho.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    cases j with
    | zero =>
      rw [iterar] at e
      have h := Nat.mul_le_mul_right v ok.1.1.2
      omega
    | succ j =>
      by_cases par : iterar j m%2=0
      · have eq := e
        rw [ultimo,T,if_pos par] at eq
        rw [peso_ultimo,par,Nat.add_zero] at p ⊢
        apply ih ok.1.2 mn p
        rw [Nat.mul_assoc]
        omega
      have otros := ok.2
      split at otros
      · exact impar_ok ih otros (by assumption) mn p e par
      simp only [Bool.and_eq_true] at otros
      have h : trit (probar z f) k n a y b t c (v%3)=true := by
        have casos : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
        rcases casos with h0|h1|h2
        · rw [h0]; exact otros.1.1
        · rw [h1]; exact otros.1.2
        · rw [h2]; exact otros.2
      rw [separar t c v]
      apply impar_ok ih h (by omega : (3*b)%3=0) _ p _ par
      · rw [← separar]; exact mn
      · rw [← separar]; exact e

end AdelantoImpar
#print axioms AdelantoImpar.correcto
