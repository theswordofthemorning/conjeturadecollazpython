/- Primeras 21 paridades obligatorias antes de una fusión baja. -/
import Encierro
namespace Franjas
open Salidas Reinicios AlturaVecinas

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def fuerza : Nat → Nat → Nat → Banda → Nat → Bool → Bool
  | 0,_,_,_,_,igual => igual
  | k+1,z,c,w,r,igual =>
    (z ≤ 4) && (0 < c) && [0,1].all fun a =>
      let j := indice z c a
      let d := distancia z c a
      let t := mover j a w
      tapa j d t || fuerza k j d t (T r) (igual && a==r%2)

def Coincide : Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | k+1,x,r => x%2=r%2 ∧ Coincide k (T x) (T r)

theorem prefijo {n k z c x y p q h r : Nat} {igual : Bool} {w : Banda}
    (hn : 500 ≤ n) (l : Llega n x y p q h)
    (f : Figura z c x y p q) (t : Dentro n x w)
    (g : fuerza k z c w r igual) : igual ∧ k ≤ h ∧ Coincide k x r := by
  induction k generalizing z c x y p q h r w igual with
  | zero => exact ⟨g,Nat.zero_le _,trivial⟩
  | succ k ih =>
    simp only [fuerza, Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨hz,hc⟩,s⟩ := g
    have hh := antes l f hc
    cases h with
    | zero => omega
    | succ h =>
      have m : Marco n (T x) (T y) := l.1 1 (by omega)
      have f' := (forma hz hc f (marcha x) (marcha y) m).1
      have t' := cubre hn f' (marcha x) m t
      have e := List.all_eq_true.mp s (x%2) (by simp; omega)
      rcases Bool.or_eq_true_iff.mp e with ee | ee
      · exact (imposible hn (sellar hn f' t' ee) (avanza l)).elim
      · obtain ⟨a,b,d⟩ := ih (avanza l) f' t' ee
        simp only [Bool.and_eq_true, beq_iff_eq] at a
        exact ⟨a.1,by omega,a.2,d⟩

theorem unico : fuerza 21 1 1 (500,500) 1989627 true = true := by decide +kernel

def fuera (n x y : Nat) : Bool := x<n || 17*n+84<2*x || 17*n+84<2*y

def corta : Nat → Nat → Nat → Nat → Bool
  | 0,n,x,y => fuera n x y
  | k+1,n,x,y => fuera n x y || (x != y && corta k n (T x) (T y))

theorem cortas : (List.range 498).all (fun i => corta 23 (i+2) (i+2) (i+3)) = true := by
  decide +kernel

def Corto (n x y h : Nat) :=
  (∀ i ≤ h, n ≤ iterar i x ∧ 2*iterar i x ≤ 17*n+84 ∧ 2*iterar i y ≤ 17*n+84) ∧
  iterar h x = iterar h y

theorem pequena {k n x y h : Nat} (l : Corto n x y h) (g : corta k n x y) : False := by
  have m : n ≤ x ∧ 2*x ≤ 17*n+84 ∧ 2*y ≤ 17*n+84 := l.1 0 (by omega)
  induction k generalizing x y h with
  | zero =>
    simp [corta,fuera] at g
    omega
  | succ k ih =>
    simp only [corta,fuera, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, bne_iff_ne] at g
    rcases g with e|⟨ne,g⟩
    · omega
    cases h with
    | zero => exact ne l.2
    | succ h =>
      exact ih ⟨fun i hi => l.1 (i+1) (by omega),l.2⟩ g (l.1 1 (by omega))

theorem uno (h : Nat) : iterar h 1 ≠ iterar h 2 := by
  induction h with
  | zero => decide
  | succ h ih => exact Ne.symm ih

theorem grande {n h : Nat} (hn : 0<n) (l : Corto n n (n+1) h) : 500≤n := by
  apply Classical.byContradiction
  intro j
  by_cases e : n=1
  · subst n
    exact (uno h l.2).elim
  have g := List.all_eq_true.mp cortas (n-2) (List.mem_range.mpr (by omega))
  rw [show n-2+2=n by omega,show n-2+3=n+1 by omega] at g
  exact (pequena l g).elim

theorem entradaUnica {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    21 ≤ h ∧ Coincide 21 n 1989627 := by
  have j : 500 ≤ n := grande hn (h:=h) ⟨fun i hi => by
    have z := l.1 i hi
    unfold Marco at z
    omega,l.2.1⟩
  exact (prefijo j l (by simp [Figura]) (by simp [Dentro]) unico).2

theorem identidad {k x r : Nat} (c : Coincide k x r) :
    2^k * iterar k x + 3^peso k r * r = 2^k * iterar k r + 3^peso k r * x := by
  induction k generalizing x r with
  | zero => simp [iterar, peso, Nat.add_comm]
  | succ k ih =>
    obtain ⟨a,b⟩ := c
    have e := congrArg (fun z => 2*z) (ih b)
    rw [iterar,iterar,peso,Nat.pow_add 3,Nat.pow_succ']
    simp only [Nat.mul_add, ← Nat.mul_assoc] at e
    have ix := marcha x
    have ir := marcha r
    rcases ix with ⟨ix,ex⟩|⟨ix,ex⟩ <;> rcases ir with ⟨ir,er⟩|⟨ir,er⟩
    · have u := congrArg (fun z => 3^peso k (T r)*z) ex
      have v := congrArg (fun z => 3^peso k (T r)*z) er
      rw [ir,Nat.pow_zero,Nat.one_mul]
      simp only [Nat.mul_left_comm (3^_) 2,Nat.mul_assoc] at e u v ⊢
      omega
    · omega
    · omega
    · have u := congrArg (fun z => 3^peso k (T r)*z) ex
      have v := congrArg (fun z => 3^peso k (T r)*z) er
      rw [ir,Nat.pow_one]
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^_) 3,
        Nat.mul_left_comm (3^_) 2, Nat.mul_assoc] at e u v ⊢
      omega

#print axioms entradaUnica

theorem mod_entrada {n m : Nat}
    (e : 2097152*m+4782969*1989627 = 2097152*4537745+4782969*n) :
    n%2097152 = 1989627 := by
  have w := congrArg (fun z : Nat => (1408713 * z) % 2097152) e
  simp only [Nat.mul_add,Nat.mul_left_comm 1408713 2097152,Nat.mul_add_mod,
    ← Nat.mul_assoc 1408713 4782969] at w
  rw [show 1408713*4782969 = 2097152*3212848 + 1 by decide,
      Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 2097152,
      Nat.mul_add_mod,Nat.mul_add_mod,Nat.one_mul,Nat.one_mul] at w
  exact w.symm

theorem residuo {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    21 ≤ h ∧ n%2097152=1989627 ∧ 65536*iterar 16 (n+1) = 531441*n+2748341 := by
  obtain ⟨hh,r⟩ := entradaUnica hn l
  have e := identidad r
  rw [show peso 21 1989627 = 14 by decide +kernel,
      show iterar 21 1989627 = 4537745 by decide +kernel] at e
  have j := mod_entrada (m:=iterar 21 n) (n:=n) e
  have en := Nat.mod_add_div n 2097152
  rw [j] at en
  clear e
  refine ⟨hh,j,?_⟩
  have hh' := (alzar 16 23548 (30+32*(n/2097152))).1
  rw [show peso 16 23548=12 by decide +kernel,
      show iterar 16 23548=190988 by decide +kernel,
      show 23548+2^16*(30+32*(n/2097152))=n+1 by omega] at hh'
  omega

theorem optimo {n h : Nat} (hn : 0<n) (f : Fusion n h)
    (b : ∀ i ≤ h, n ≤ iterar i n) :
    ∃ i ≤ h, 531441*n+2748341 ≤ 65536 * max (iterar i n) (iterar i (n+1)) := by
  apply Classical.byContradiction
  intro r
  have techo (i : Nat) (hi : i ≤ h) :
      65536 * max (iterar i n) (iterar i (n+1)) < 531441*n+2748341 :=
    Nat.lt_of_not_ge (fun e => r ⟨i,hi,e⟩)
  have g := grande hn (h:=h) ⟨fun i hi => by
    have := techo i hi
    have := b i hi
    omega,f.2⟩
  have l : Llega n n (n+1) 0 0 h := by
    refine ⟨fun i hi => ?_, f.2, by rw [f.1]⟩
    unfold Marco
    have := techo i hi
    have := b i hi
    omega
  obtain ⟨hh,_,e⟩ := residuo hn l
  exact r ⟨16,by omega,by omega⟩

#print axioms residuo
#print axioms optimo
end Franjas
