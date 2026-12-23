import CodexBLectorDeBanda

/- Codex B · La entrada en la banda se detiene con el prefijo
   leído. El bloque posterior conserva su recuento exacto para
   cualquier paso impar, incluidos todos los tritos fijados. -/
namespace CodexBCuentaDeLaBanda
open Salidas (T)
open CodexBLectorDeBanda (Test bifurca si no par termina obliga bloque busca)
open Finset
attribute [local irreducible] T
variable {n a b m : ℕ} {f g : Test}
set_option maxHeartbeats 1600000

def unos (f : Test) (x : ℕ) : ℕ := if f x then 1 else 0
def ley (f : Test) (n a : ℕ) := ∀ z d : ℕ, d%2=1 →
  ∑ i ∈ range (2^n), unos f (z+d*i)=a

theorem todos (n : ℕ) : ley si n (2^n) := by intro z d h;simp [unos,si]
theorem nadie (n : ℕ) : ley no n 0 := by intro z d h;simp [unos,no]

theorem divide (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    omega

theorem rama (p : ley f n a) (q : ley g n b) : ley (bifurca f g) (n+1) (a+b) := by
  intro z d h
  have e (x : ℕ) (t : x%2=0) :
      ∑ i ∈ range (2^n), unos (bifurca f g) (x+d*(2*i)) = a := by
    rw [←p (T x) d h]
    apply sum_congr rfl
    intro i _
    have v : (x+d*(2*i))%2=0 := by rw [mul_left_comm];omega
    have w : T (x+d*(2*i))=T x+d*i := by
      rw [T,T,ite_eq_left v,ite_eq_left t,mul_left_comm d 2];omega
    rw [unos,bifurca,ite_eq_left v,w,unos]
  have o (x : ℕ) (t : x%2≠0) :
      ∑ i ∈ range (2^n), unos (bifurca f g) (x+d*(2*i)) = b := by
    have u : (3*d)%2=1 := by omega
    rw [←q (T x) (3*d) u]
    apply sum_congr rfl
    intro i _
    have v : (x+d*(2*i))%2≠0 := by rw [mul_left_comm];omega
    have w : T (x+d*(2*i))=T x+3*d*i := by
      rw [T,T,ite_eq_right v,ite_eq_right t,mul_left_comm d 2,mul_assoc 3];omega
    rw [unos,bifurca,ite_eq_right v,w,unos]
  rw [pow_succ',divide]
  simp only [show ∀ i : ℕ, z+d*(2*i+1)=z+d+d*(2*i) from fun i=>by ring]
  by_cases t : z%2=0
  · rw [e z t,o (z+d) (by omega)]
  rw [o z t,e (z+d) (by omega),add_comm]

theorem par_ley (n : ℕ) : ley par (n+1) (2^n) := by
  simpa [par] using rama (todos n) (nadie n)

theorem final (m n : ℕ) : ley (termina m) (n+(m+1)) ((2^m-1)*2^n) := by
  induction m with
  | zero => simpa [termina] using nadie (n+(0+1))
  | succ m ih =>
    have u := rama (par_ley (n+m)) ih
    have h : 2^m>0 := by positivity
    rw [show 2^(n+m)+(2^m-1)*2^n=(2^(m+1)-1)*2^n by
      rw [pow_add,pow_succ',mul_comm (2^n),←add_mul];congr 1;omega] at u
    exact u

theorem seguir (a : ℕ) (p : ley f n b) : ley (obliga f a) (n+a) b := by
  induction a with
  | zero => exact p
  | succ a ih =>
    rw [obliga]
    have t := rama (nadie _) ih
    rw [zero_add] at t
    exact t

theorem sello (m n : ℕ) : ley (bloque m) (n+(m+5)) ((2^m-1)*2^n) :=
  seguir 4 (final m n)

def entran : ℕ → ℕ → ℕ → ℕ
  | 0,p,q => if p<2*q then 1 else 0
  | n+1,p,q => if p<2*q then 2^(n+1) else
    entran n p (2*q)+entran n (3*p) (2*q)

theorem visita {N M : ℕ} {F : Test} (h : ∀ u, ley F (u+N) (M*2^u)) (n p q : ℕ) :
    ley (busca (F) n p q) (n+N) ((M)*entran n p q) := by
  induction n generalizing p q with
  | zero =>
    rw [busca,entran]
    split
    · simpa using h 0
    rw [mul_zero];exact nadie _
  | succ n ih =>
    rw [busca,entran]
    split
    · exact h _
    rw [mul_add,show n.succ+N=n+N+1 by omega]
    exact rama (ih _ _) (ih _ _)

theorem cantidad (n m p q : ℕ) :
    ley (busca (bloque m) n p q) (n+(m+5)) ((2^m-1)*entran n p q) :=
  visita (sello m) n p q

end CodexBCuentaDeLaBanda
#print axioms CodexBCuentaDeLaBanda.rama
#print axioms CodexBCuentaDeLaBanda.sello
#print axioms CodexBCuentaDeLaBanda.cantidad
#print axioms CodexBCuentaDeLaBanda.visita
