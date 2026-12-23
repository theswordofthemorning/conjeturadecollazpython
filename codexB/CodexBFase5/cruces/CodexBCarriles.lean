import CodexBDireccionPar

/- Codex B · Cálculo simultáneo de varias órbitas en un natural.
   Cada posición ocupa 1024 bits. La igualdad de los resultados
   da una igualdad en cada posición bajo cotas explícitas. -/
namespace CodexBCarriles
open Salidas Reinicios

set_option exponentiation.threshold 2048

def R : ℕ := 2^1024
theorem base : 1<R := by decide +kernel

def junta : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+R*junta n (fun i=>f (i+1))

def Cabe (n : ℕ) (f : ℕ → ℕ) := ∀ i<n, f i<R

variable {n x y : ℕ} {f g : ℕ → ℕ}

theorem cola (p : Cabe (n+1) f) : Cabe n (fun i=>f (i+1)) :=
  fun i h=>p (i+1) (Nat.succ_lt_succ h)

theorem congr_junta (h : ∀ i<n, f i=g i) : junta n f=junta n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [junta,junta,h 0 (by omega),ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1))
      (fun i hi=>h _ (by omega))]

theorem suma (f g : ℕ → ℕ) (n : ℕ) :
    junta n f+junta n g=junta n (fun i=>f i+g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [junta,junta,junta,←ih (fun i=>f (i+1)) (fun i=>g (i+1))]
    ring

theorem producto (a n : ℕ) (f : ℕ → ℕ) :
    a*junta n f=junta n (fun i=>a*f i) := by
  induction n generalizing f with
  | zero => simp [junta]
  | succ n ih =>
    rw [junta,junta,←ih (fun i=>f (i+1))]
    ring

theorem nulo (n : ℕ) : junta n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [junta,ih,mul_zero,zero_add]

theorem constante (a n : ℕ) :
    a*junta n (fun _=>1)=junta n (fun _=>a) := by rw [producto];simp

theorem alta (p : x<R) (a : ℕ) : (x+R*a)/R=a := by
  rw [Nat.add_mul_div_left _ _ (Nat.lt_trans Nat.zero_lt_one base),Nat.div_eq_of_lt p,zero_add]

theorem baja (p : x<R) (a : ℕ) : (x+R*a)%R=x := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]

theorem separa (p : Cabe n f) (q : Cabe n g) (h : junta n f=junta n g) :
    ∀ i<n, f i=g i := by
  induction n generalizing f g with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [junta,junta] at h
    intro i hi
    cases i with
    | zero =>
      exact (baja (p 0 (by omega)) _).symm.trans
        ((congrArg (·%R) h).trans (baja (q 0 (by omega)) _))
    | succ i =>
      apply ih (cola p) (cola q) _ i (by omega)
      exact (alta (p 0 (by omega)) _).symm.trans
        ((congrArg (·/R) h).trans (alta (q 0 (by omega)) _))

theorem por_partes (p : x<R) (q : y<R) (a b : ℕ) :
    ((x+R*a) &&& (y+R*b))=(x &&& y)+R*(a &&& b) := by
  have i : ((x+R*a) &&& (y+R*b))%R=(x &&& y) := by
    rw [show R=2^1024 from rfl,Nat.and_mod_two_pow,←show R=2^1024 from rfl,baja p,baja q]
  have j : ((x+R*a) &&& (y+R*b))/R=(a &&& b) := by
    rw [show R=2^1024 from rfl,Nat.and_div_two_pow,←show R=2^1024 from rfl,alta p,alta q]
  exact (Nat.mod_add_div _ R).symm.trans (by rw [i,j])

theorem inter (p : Cabe n f) (q : Cabe n g) :
    (junta n f &&& junta n g)=junta n (fun i=>f i &&& g i) := by
  induction n generalizing f g with
  | zero => rw [junta,junta,junta,Nat.and_zero]
  | succ n ih =>
    rw [junta,junta,junta,por_partes (p 0 (by omega)) (q 0 (by omega)),ih (cola p) (cola q)]

end CodexBCarriles
#print axioms CodexBCarriles.separa
#print axioms CodexBCarriles.inter
