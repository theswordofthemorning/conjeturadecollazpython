import CimaCiclo
import GiroMinimo

/- Un número con k unos, un par y m unos alcanza altura suficiente
   para forzar la espera de otro origen hasta k+m−1. Los ganadores
   por orden natural y por coste se eligen de manera independiente. -/
namespace DosRachasCima
open Salidas Reinicios MinimoCima BandasLibres

theorem techo (d x : Nat) : 2^d*(iterar d x+1) ≤ 3^d*(x+1) := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih =>
    have t : 2*(T x+1)≤3*(x+1) := by unfold T; split <;> omega
    rw [Nat.pow_succ',Nat.pow_succ,iterar,Nat.mul_assoc 2,Nat.mul_assoc (3^d)]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 (ih (T x))) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ t

theorem largo {x u s y d : Nat} (sube : 3^s*(x+1) < 2^s*(u+1))
    (menor : y≤x) (llega : u≤iterar d y) : s<d := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (by omega : d≤s)
  rw [e,Nat.pow_add,Nat.pow_add] at sube
  apply Nat.not_le_of_gt sube
  calc
    _ ≤ 2^n*(2^d*(iterar d y+1)) := by
      rw [Nat.mul_comm (2^d),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 3^n*(3^d*(x+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) n)
      (Nat.le_trans (techo d y) (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ac_rfl

theorem ciclo (j : Nat) : iterar j 1≤2 ∧ iterar j 2≤2 := by
  induction j with
  | zero => decide
  | succ j ih => exact ⟨ih.2,ih.1⟩

theorem fisico {u s x d : Nat} (pequeno : 2<u) (p : 0<x)
    (sube : 3^s*(x+1) < 2^s*(u+1)) (h : u≤iterar d x) :
    ∃ y, 1<y ∧ y≤x ∧ ¬CimaCiclo.visita y (s+1) := by
  induction x using Nat.strongRecOn generalizing d with
  | ind x ih =>
    have m : x≠1 := by
      rintro rfl
      have := (ciclo d).1
      omega
    by_cases a : CimaCiclo.visita x (s+1)
    · obtain ⟨y,j,f,g,v⟩:=a
      have b:=largo sube (Nat.le_refl _) h
      obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le (by omega : s+1≤d)
      rw [sumar,←v,←sumar] at h
      have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (3^s)
          (by omega : y+1≤x+1)) sube
      obtain ⟨z,i,k,r⟩:=ih y g f t h
      exact ⟨z,i,by omega,r⟩
    exact ⟨x,by omega,Nat.le_refl _,a⟩

theorem precio {u s x d : Nat} (pequeno : 2<u) (p : 0<x)
    (sube : 3^s*(x+1) < 2^s*(u+1)) (h : u≤iterar d x)
    (costo : num x d<den x d*(x+2)) :
    ∃ y j, 1<y ∧ y≤x ∧ s<j ∧ 2^j<3^peso j y ∧
      ∀ b, libre j (peso j y) b y (iterar j y) := by
  obtain ⟨y,j,f⟩:=existe u (by omega)
  have a := Nat.lt_of_le_of_lt (origen f p h) costo
  have v:=Nat.lt_of_mul_lt_mul_left a
  have l:=DosRachasCima.largo sube (by omega : y≤x) f.2.1
  have m : y≠1 := by
    rintro rfl
    have := (ciclo j).1
    have := f.2.1
    omega
  have u0 : x+1<u+1 := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (x+1)
      (Nat.pow_le_pow_left (by decide : 2≤3) s)) sube)
  have e := f.2.1
  have py := f.1
  refine ⟨y,j,by omega,by omega,l,?_,prohibe (by omega) f⟩
  have z:=Nat.lt_of_le_of_lt (f.2.2 x d p h).1 (Nat.mul_lt_mul_of_pos_right costo (positivo y j))
  rw [Nat.mul_comm (den x d) (x+2), Nat.mul_right_comm (x+2)] at z
  have v':=Nat.lt_of_mul_lt_mul_right z
  rw [Nat.mul_comm (x+2)] at v'
  unfold num den at v'
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le v'
    (Nat.mul_le_mul_left _ (by omega : x+2≤iterar j y+1)))

theorem rachas {k m x a q : Nat}
    (h : x+1=2^k*a) (c : 3^k*a+1=2^(m+1)*q) :
    iterar (k+m+1) x+1=3^m*q ∧ peso (k+m+1) x=k+m := by
  have u:=repetir vuelta1 k x a h
  rw [Nat.one_mul] at u
  rw [Nat.pow_succ',Nat.mul_assoc] at c
  have par : iterar k x%2=0 := by omega
  have p : T (iterar k x)+1=2^m*q := by simp [T,par]; omega
  have v:=repetir vuelta1 m (T (iterar k x)) q p
  rw [Nat.one_mul] at v
  rw [show k+m+1=k+(m+1) by omega,IntervaloVisita.suma,sumar,peso,iterar,par,
      peso_unos h,peso_unos p]
  exact ⟨v,by omega⟩

theorem ventajas {k m x a q s : Nat} (hk : 0<k) (e : k+m=s+2)
    (h : x+1=2^k*a) (c : 3^k*a+1=2^(m+1)*q) :
    3^s*(x+1) < 2^s*(iterar (k+m+1) x+1) ∧
    num x (k+m+1) < den x (k+m+1)*(x+2) := by
  obtain ⟨u,v⟩:=rachas h c
  have t := piso x (k+m+1)
  unfold den num at *
  rw [v] at t ⊢
  constructor
  · rw [e] at t ⊢
    rw [Nat.pow_add 3 s 2, show s+2+1=s+3 by omega, Nat.pow_add 2 s 3] at t
    rw [show s+2+1=s+3 by omega]
    rw [Nat.mul_right_comm,Nat.mul_right_comm (2^s)] at t
    have p : 0<3^s*(x+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    omega
  rw [u,show x+2=x+1+1 by omega,h,Nat.pow_add 3 k m,show k+m+1=k+(m+1) by omega,Nat.pow_add 2 k (m+1)]
  calc
    _ = 3^m*(2^k*(2^(m+1)*q)) := by ac_rfl
    _ = 3^m*(3^k*(2^k*a)+2^k) := by
      rw [←c,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^k)]
    _ < 3^m*(3^k*(2^k*a)+3^k) := Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (Nat.pow_lt_pow_left (by decide : 2<3) (by omega : k≠0)) _)
      (Nat.pow_pos (by decide))
    _ = _ := by rw [Nat.mul_comm (3^k) (3^m),Nat.mul_assoc,Nat.mul_add (3^k),Nat.mul_one]

#print axioms techo
#print axioms fisico
#print axioms precio
#print axioms rachas
#print axioms ventajas
end DosRachasCima
