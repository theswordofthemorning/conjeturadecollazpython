/- Altura física estrictamente por debajo de (256N+462)/27.
   Z=2+p-q admite dos impares de ventaja a la derecha. -/
import MargenDatos
import VisitaVecinas
namespace Franjas.Margen
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def Caja (n x y : Nat) := n≤x ∧ 27*x<256*n+462 ∧ 27*y<256*n+462

def Dibujo (z c x y p q : Nat) :=
  if z=0 then q=p+2 ∧ y=9*x+c ∧ c≠1 ∧ c≠3 else Figura (z-1) c x y p q

def evalua (r : Linea) (n : Nat) := r.1*n+r.2
def Bajo (n x y p q : Nat) :=
  ∃ z c, Dibujo z c x y p q ∧ 0<c ∧ 3888*x+38880 < evalua (umbral z c (x%27)) n

def marca (z c t : Nat) := z == 1 && c == 11 && t == 20
def nivel (z c a : Nat) := z+a-(a+c)%2
def salto (z c a : Nat) :=
  if z=0 then (c-3)/2 else if nivel z c a=0 then (3*c+1)/2 else distancia (z-1) c a

def compara (u v : Linea) (a : Nat) :=
  3^a*u.1 ≤ 2*v.1 &&
  3^a*evalua u 500 + 3888*a + 77760 ≤ 2*evalua v 500 + 3^a*38880

def prueba (z c t a : Nat) : Bool :=
  let j := nivel z c a
  let d := salto z c a
  let u := umbral z c t
  let v := umbral j d (resto t a)
  (z == 0 && (a != 1 || c < 5 || c%2 != 1)) ||
    u == (3888,38880) || marca z c t || d == 0 || v == tope j d || compara u v a

def filaBarrera (z c : Nat) := (List.range 27).all fun t => prueba z c t 0 && prueba z c t 1

set_option maxHeartbeats 50000000 in
theorem comprobadas :
    ((List.range 5).all fun z => (List.range 54).all fun c => filaBarrera z (c+1)) = true :=
  by decide +kernel

theorem grandeZ {z : Nat} (c t : Nat) (h : 5≤z) : umbral z c t = tope z c := by
  rw [show z=z-5+5 by omega]
  rfl

theorem grandeC {c : Nat} (z t : Nat) (h : 26≤c) : umbral z c t = tope z c := by
  by_cases a : 5≤z
  · exact grandeZ c t a
  rw [show c=c-26+26 by omega]
  have g : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem debajo {n x y p q z c : Nat} (m : Caja n x y) (f : Dibujo z c x y p q) :
    3888*x+38880 < evalua (tope z c) n := by
  unfold Caja at m
  unfold Dibujo at f
  by_cases a : z=0
  · simp [a,evalua,tope] at f ⊢
    omega
  by_cases b : z=1
  · simp [b,Figura,evalua,tope] at f ⊢
    omega
  simp [a,b,evalua,tope]
  omega

theorem comparar {n x a y : Nat} {u v : Linea} (hn : 500≤n)
    (h : compara u v a) (b : 3888*x+38880 < evalua u n) (e : Paso x y a) :
    3888*y+38880 < evalua v n := by
  simp only [compara,Bool.and_eq_true,decide_eq_true_eq,evalua] at h
  have z := Nat.mul_le_mul_right (n-500) h.1
  rw [Nat.mul_sub,Nat.mul_sub, Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at z
  have r := Nat.mul_le_mul_left u.1 hn
  have s := Nat.mul_le_mul_left v.1 hn
  unfold evalua at *
  rcases e with ⟨rfl,e⟩|⟨rfl,e⟩ <;> simp only [Nat.pow_zero,Nat.pow_one] at h z <;> omega

theorem moverDibujo {n z c x y p q u v a b : Nat} (hz : z≤4) (hc : 0<c) (hn : 500≤n)
    (f : Dibujo z c x y p q) (m0 : Caja n x y) (i : Paso x u a) (d : Paso y v b) (m : Caja n u v)
    (ne : u≠v) :
    Dibujo (nivel z c a) (salto z c a) u v (p+a) (q+b) ∧
    0<salto z c a ∧ (55≤c → 26≤salto z c a) ∧
    (z=0 → a=1 ∧ 5≤c ∧ c%2=1) := by
  unfold Caja at m m0
  have h : b=(a+c)%2 := by
    have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;>
      rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;>
      simp [Dibujo,Figura] at f <;> omega
  unfold salto nivel distancia indice
  rw [← h]
  have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;>
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;>
    simp [Dibujo,Figura] at f ⊢ <;> omega

#print axioms comprobadas
end Franjas.Margen
