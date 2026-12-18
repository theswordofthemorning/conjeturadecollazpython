import RedondeoCuatro

/-! Comprobador de los certificados positivos. El campo b conserva el
desplazamiento más 45 para trabajar con naturales. -/
namespace AltasCuatro
open Salidas Reinicios CuatroImpares

structure Ficha where
  a : Nat
  b : Nat
  r : Nat
  h : Nat
  t : Nat
  e : Nat
  m : Nat

def siete : List Nat := [0,14,36,48,60,84,92]

def inicio (f : Ficha) := f.a+589824*f.e

def evaluar (f : Ficha) : Bool :=
  decide (f.b ∈ siete ∧ 17≤f.h ∧ f.h≤30 ∧ f.a<589824 ∧
    f.e<9*2^(f.h-16) ∧ f.e%2^(f.h-16)=f.t ∧ f.e%9=f.r ∧
    0<f.m ∧ f.m<inicio f ∧ 81*f.m+225=64*inicio f+4*f.b ∧
    2^f.h*81=589824*(9*2^(f.h-16)) ∧
    iterar (f.h+6) f.m=iterar f.h (inicio f) ∧
    peso (f.h+6) f.m=peso f.h (inicio f)+4)

def Realiza (f : Ficha) (v : Nat) : Prop :=
  let t := f.e+9*2^(f.h-16)*v
  let n := f.a+589824*t
  let m := f.m+2^(f.h+6)*v
  f.b ∈ siete ∧ 17≤f.h ∧ f.h≤30 ∧ f.a<589824 ∧
    f.e<9*2^(f.h-16) ∧ t%2^(f.h-16)=f.t ∧ t%9=f.r ∧
    0<m ∧ m<n ∧ 81*m+225=64*n+4*f.b ∧
    iterar (f.h+6) m=iterar f.h n ∧ peso (f.h+6) m=peso f.h n+4

theorem realiza {f : Ficha} (ok : evaluar f=true) (v : Nat) : Realiza f v := by
  unfold evaluar at ok
  obtain ⟨b,l,h,a,e,t,r,pos,mn,id,c,y,w⟩ := of_decide_eq_true ok
  have eq : f.a+589824*(f.e+9*2^(f.h-16)*v)=inicio f+2^f.h*(81*v) := by
    unfold inicio
    rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc 589824,← c,Nat.mul_assoc]
  have g := alzar f.h (inicio f) (81*v)
  have u := alzar (f.h+6) f.m v
  rw [w,y,Nat.pow_add 3,Nat.mul_assoc (3^peso f.h (inicio f))] at u
  unfold Realiza
  dsimp only
  rw [eq]
  have ct : (f.e+9*2^(f.h-16)*v)%2^(f.h-16)=f.t := by
    rw [Nat.mul_comm 9,Nat.mul_assoc,Nat.add_mul_mod_self_left,t]
  have cr : (f.e+9*2^(f.h-16)*v)%9=f.r := by
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,r]
  have m : 2^(f.h+6)*v=64*(2^f.h*v) := by rw [Nat.pow_add,show 2^6=64 by decide]; ac_rfl
  have n : 2^f.h*(81*v)=81*(2^f.h*v) := by ac_rfl
  refine ⟨b,l,h,a,e,ct,cr,by omega,by omega,by omega,?_,?_⟩
  · rw [g.1,u.1]
  rw [g.2,u.2]

theorem combina {l r : List Ficha} (a : l.all evaluar=true) (b : r.all evaluar=true) :
    (l++r).all evaluar=true := by rw [List.all_append,a,b]; rfl

end AltasCuatro
#print axioms AltasCuatro.realiza
