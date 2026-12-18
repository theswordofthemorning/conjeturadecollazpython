import FechaImpar
namespace ReglaImpar
open Salidas Reinicios FechaImpar
set_option maxHeartbeats 2200000

theorem inferior (d h n k b : Nat) (r : k=2^h*b) (par : b%2=0)
    (p : peso h n = d) (i : iterar h n%2=1)
    (prueba : cerrado 20 (3*d-2) n k (iterar h n) (3^d*b) = true)
    (v l : Nat) (antes : l<d) : ¬ Cita (n+k*v) l := by
  have eq := alzar h n (b*v)
  rw [← Nat.mul_assoc (2^h) b, ← r,p, ← Nat.mul_assoc (3^d) b] at eq
  apply retroceder eq.2 _ _ antes
  · rw [eq.1, Nat.add_mod, Nat.mul_mod _ v, Nat.mul_mod _ b,par,i]
    simp
  intro m j pm f
  rw [eq.1] at f
  exact no_menor prueba pm f

theorem superior (d h n k b l m p w : Nat)
    (crece : k*p=2^h*b) (par : b%2=0)
    (gan : 3^(d+1)*b=3^peso l m*w)
    (a : peso h n=d+1) (i : iterar h n % 2 = 1)
    (em : 0<m) (mn : m<n) (mm : 2^l*w≤k*p)
    (mmj : peso l m ≤ 3*d+1) (fin : iterar l m=iterar h n)
    (v : Nat) : Cita (n+k*p*v) d := by
  have eq := alzar h n (b*v)
  rw [← Nat.mul_assoc (2^h) b, ← crece,a, ← Nat.mul_assoc (3^(d+1)) b,gan] at eq
  have visita := alzar l m (w*v)
  rw [← Nat.mul_assoc (2^l) w, ← Nat.mul_assoc (3^peso l m) w,fin] at visita
  refine ⟨h, m+2^l*w*v,l,eq.2,?_,by omega,?_,by rw [visita.2]; exact mmj,?_⟩
  · rw [eq.1,← gan,Nat.add_mod,Nat.mul_mod _ v,Nat.mul_mod _ b,par,i]
    simp
  · have := Nat.mul_le_mul_right v mm
    omega
  rw [visita.1,eq.1]

theorem progresion {d k n t p e i j r s : Nat}
    (good : ∀ v, Cita (n+k*t+k*p*v) d)
    (m : 589824=k*e) (inv : e*i=1+p*j) (op : 1+e*r=p*s)
    (u : Nat) : ∃ t0, ∀ v, Cita (n+k*u+589824*(t0+p*v)) d := by
  refine ⟨i*t+r*u, fun v => ?_⟩
  have x : u+e*(i*t+r*u+p*v) = t+p*(j*t+s*u+e*v) := by
    calc
      _ = e*i*t+(1+e*r)*u+e*(p*v) := by
          simp only [Nat.mul_add,Nat.add_mul, Nat.one_mul]
          ac_rfl
      _ = t+p*(j*t+s*u+e*v) := by
          rw [op,inv]
          simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
          ac_rfl
  rw [m,Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, x, Nat.mul_add k t,
      ← Nat.add_assoc, ← Nat.mul_assoc k p]
  exact good _

structure Ficha where
  d : Nat
  h : Nat
  n : Nat
  k : Nat
  b : Nat
  p : Nat
  t : Nat
  l : Nat
  m : Nat
  h1 : Nat
  b1 : Nat
  e : Nat
  i : Nat
  j : Nat
  r : Nat
  s : Nat

def verificar (f : Ficha) : Bool :=
  let x := f.n+f.k*f.t
  decide (f.k=2^f.h*f.b ∧ f.b%2=0 ∧ peso f.h f.n=f.d ∧ iterar f.h f.n%2=1) &&
    cerrado 20 (3*f.d-2) f.n f.k (iterar f.h f.n) (3^f.d*f.b) &&
    decide (f.k*f.p=2^f.h1*f.b1 ∧ f.b1%2=0 ∧
      3^(f.d+1)*f.b1=3^peso f.l f.m*2 ∧
      peso f.h1 x=f.d+1 ∧ iterar f.h1 x%2=1 ∧
      0<f.m ∧ f.m<x ∧ 2^f.l*2≤f.k*f.p ∧ peso f.l f.m≤3*f.d+1 ∧
      iterar f.l f.m=iterar f.h1 x) &&
    decide (589824=f.k*f.e ∧ f.e*f.i=1+f.p*f.j ∧ 1+f.e*f.r=f.p*f.s)

def PrimeraFecha (a d p : Nat) :=
  (∀ t l, l<d → ¬ Cita (a+589824*t) l) ∧
  (∃ t0, ∀ v, Cita (a+589824*(t0+p*v)) d)

theorem correcto {f : Ficha} (ok : verificar f=true) (u : Nat) :
    PrimeraFecha (f.n+f.k*u) f.d f.p := by
  simp only [verificar,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨a,b,c,g⟩,prueba⟩,unir⟩,m,inv,op⟩
  constructor
  · intro t l antes
    rw [m,Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add]
    exact inferior _ _ _ _ _ a b c g prueba _ _ antes
  obtain ⟨a1,par,gan,po,im,em,mn,mm,j,fin⟩ := unir
  have h := superior _ _ _ _ _ _ _ _ 2 a1 par gan po im em mn mm j fin
  exact progresion h m inv op u

end ReglaImpar
#print axioms ReglaImpar.inferior
#print axioms ReglaImpar.superior
#print axioms ReglaImpar.progresion
#print axioms ReglaImpar.correcto
