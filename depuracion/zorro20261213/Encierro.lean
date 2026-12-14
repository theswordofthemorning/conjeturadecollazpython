/- Fusión equilibrada de vecinos bajo el techo 17n/2. Las franjas se
   verifican en el núcleo. z=0 indica ventaja derecha de un impar,
   z=1 pesos iguales y z≥2 ventaja izquierda de z-1 impares. -/
import Franjas
import AlturaVecinas

namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Figura (z c x y p q : Nat) : Prop :=
  if z=0 then q=p+1 ∧ y=3*x+c
  else p=q+(z-1) ∧ 3^(z-1)*y=x+c

def Marco (n x y : Nat) := n ≤ x ∧ 2*x ≤ 17*n ∧ 2*y ≤ 17*n
def Dentro (n x : Nat) (r : Banda) := r.1*n ≤ 500*x ∧ 500*x ≤ r.2*n

def indice (z c a : Nat) := z+a-(a+c)%2

def distancia (z c a : Nat) :=
  let b := (a+c)%2
  let j := indice z c a
  if z=0 then
    if j=0 then (3^b*c+b-3*a)/2 else (c-1)/2
  else if j=0 then (3*c+1)/2 else (3^a*c+3^(j-1)*b-a)/2

def mover (j a : Nat) (r : Banda) : Banda :=
  (max 500 (3^a*r.1/2), min (if j=0 then 1417 else 4250) ((3^a*r.2+a+1)/2))

theorem forma {n z c x y p q u v a b : Nat} (hz : z ≤ 4)
    (hc : 0<c) (f : Figura z c x y p q)
    (i : Paso x u a) (d : Paso y v b) (m : Marco n u v) :
    Figura (indice z c a) (distancia z c a) u v (p+a) (q+b) ∧
    (59 ≤ c → 29 ≤ distancia z c a) := by
  unfold Marco at m
  have h : b=(a+c)%2 := by
    unfold Figura at f
    have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;>
      rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;> simp at f <;> omega
  unfold distancia indice
  rw [← h]
  have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;>
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;>
    simp [Figura] at f ⊢ <;> omega

theorem altura {n z c x y p q : Nat} (m : Marco n x y) (f : Figura z c x y p q) :
    Dentro n x (500, if z=0 then 1417 else 4250) := by
  unfold Dentro Marco Figura at *
  split at f <;> simp_all only [if_true, if_false] <;> omega

theorem cubre {n z c x u v p q a : Nat} {r : Banda}
    (hn : 500 ≤ n) (f : Figura z c u v p q) (i : Paso x u a)
    (m : Marco n u v) (r0 : Dentro n x r) : Dentro n u (mover z a r) := by
  have h := altura m f
  unfold Dentro at *
  simp only [mover, Nat.max_def, Nat.min_def]
  suffices iz : 3^a*r.1/2*n ≤ 500*u by
    suffices de : 500*u ≤ (3^a*r.2+a+1)/2*n by
      constructor
      · split <;> first | exact h.1 | exact iz
      · by_cases hj : z=0 <;> simp only [hj, ↓reduceIte] at h ⊢ <;> split <;> first | exact h.2 | exact de
    have e := Nat.mul_le_mul_right n (show 3^a*r.2+a ≤ (3^a*r.2+a+1)/2*2 by omega)
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;>
      simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.add_mul,
          Nat.mul_right_comm _ 2 n, Nat.mul_assoc 3 r.2 n, Nat.add_zero] at e ⊢ <;> omega
  · have e := Nat.mul_le_mul_right n (Nat.div_mul_le_self (3^a*r.1) 2)
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;>
      simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_right_comm _ 2 n,
        Nat.mul_assoc 3 r.1 n] at e ⊢ <;> omega

def tapa (z c : Nat) (r : Banda) : Bool :=
  (r.2 < r.1) || ((0 < c) && (tabla z c).any (fun s => s.1 ≤ r.1 && r.2 ≤ s.2))

def cierre (z c : Nat) : Bool :=
  (tabla z c).all fun r => [0,1].all fun a =>
    tapa (indice z c a) (distancia z c a) (mover (indice z c a) a r)

def fila (z : Nat) := (List.range 59).all (cierre z)

set_option maxHeartbeats 8000000 in
theorem cerradas : (List.range 5).all fila = true := by decide +kernel

def Preso (n x y p q : Nat) : Prop :=
  ∃ z c, Figura z c x y p q ∧ 0<c ∧ ∃ r ∈ tabla z c, Dentro n x r

theorem sellar {n z c x y p q : Nat} {r : Banda} (hn : 500 ≤ n)
    (f : Figura z c x y p q) (t : Dentro n x r) (s : tapa z c r) :
    Preso n x y p q := by
  simp only [tapa, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at s
  unfold Dentro at *
  rcases s with e | ⟨hc,w,hw,a,b⟩
  · have := Nat.mul_lt_mul_of_pos_right e (show 0<n by omega)
    omega
  · exact ⟨z,c,f,hc,w,hw,Nat.le_trans (Nat.mul_le_mul_right n a) t.1,
      Nat.le_trans t.2 (Nat.mul_le_mul_right n b)⟩

theorem cola {n z c x y p q : Nat}
    (m : Marco n x y) (f : Figura z c x y p q)
    (hc : 0<c) (h : 5 ≤ z ∨ 29 ≤ c) : Preso n x y p q := by
  refine ⟨z,c,f,hc,_,?_,altura m f⟩
  rcases h with a|a <;> simp [tabla,a]

theorem entrada {n x y p q u v a b : Nat}
    (hn : 500 ≤ n) (m0 : Marco n x y) (i : Paso x u a) (d : Paso y v b) (m : Marco n u v)
    (k : Nat) (eq : p=q+(4+k)) (e : x<3^(4+k)*y) : Preso n u v (p+a) (q+b) := by
  have h : 27 ≤ 3^(3+k) := by
    rw [Nat.pow_add]
    have := Nat.pow_pos (n:=k) (show 0 < 3 by decide)
    omega
  rw [show 4+k=3+k+1 by omega,Nat.pow_succ', Nat.mul_assoc] at e
  rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩
  · apply cola (z:=5+k) (c:=3^(4+k)*v-u) m _ _ (by omega)
    all_goals
      rw [d, Nat.mul_left_comm (3^(3+k)) 2 v] at e
      simp [Figura,show 5+k-1=4+k by omega,show 4+k=3+k+1 by omega,Nat.pow_succ', Nat.mul_assoc]
      omega
  · have hd := congrArg (fun z => 3^(3+k)*z) d
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^(3+k))] at hd
    have hc : 14 ≤ 3^(3+k)*v-u := by omega
    have f : Figura (4+k) (3^(3+k)*v-u) u v (p+0) (q+1) := by
      simp [Figura,show 4+k-1=3+k by omega]
      omega
    by_cases j : k=0 ∧ 3^(3+k)*v-u < 29
    · obtain ⟨rfl,hj⟩ := j
      have g : (List.range 15).all (fun c => tapa 4 (14+c) (500,2125)) = true := by decide +kernel
      have hh := List.all_eq_true.mp g (3^(3+0)*v-u-14) (List.mem_range.mpr (by omega))
      rw [show 14+(3^(3+0)*v-u-14) = 3^(3+0)*v-u by omega] at hh
      exact sellar (by omega) f (by unfold Dentro Marco at *; simp; omega) hh
    · exact cola m f (by omega) (by omega)
  · apply cola (z:=6+k) (c:=3^(5+k)*v-u) m _ _ (by omega)
    all_goals
      rw [d, Nat.mul_left_comm (3^(3+k)) 2 v] at e
      simp [Figura,show 6+k-1=5+k by omega,show 5+k=3+k+1+1 by omega,Nat.pow_succ', Nat.mul_assoc]
      omega
  · have hd := congrArg (fun z => 3^(3+k)*z) d
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^(3+k))] at hd
    apply cola (z:=5+k) (c:=3^(4+k)*v-u) m _ _ (by omega)
    all_goals
      simp [Figura,show 5+k-1=4+k by omega,show 4+k=3+k+1 by omega,Nat.pow_succ', Nat.mul_assoc]
      omega

theorem mantiene {n x y p q u v a b : Nat} (hn : 500 ≤ n) (m0 : Marco n x y)
    (i : Paso x u a) (d : Paso y v b) (m : Marco n u v) (r : Preso n x y p q) :
    Preso n u v (p+a) (q+b) := by
  obtain ⟨z,c,f,hc,w,hw,t⟩ := r
  by_cases hz : z ≤ 4
  · obtain ⟨f',hd⟩ := forma hz hc f i d m
    by_cases j : c < 59
    · have g := List.all_eq_true.mp cerradas z (List.mem_range.mpr (by omega))
      have g' := List.all_eq_true.mp g c (List.mem_range.mpr j)
      have ha : a ∈ [0,1] := by simp; unfold Paso at i; omega
      exact sellar hn f' (cubre hn f' i m t)
        (List.all_eq_true.mp (List.all_eq_true.mp g' w hw) a ha)
    · exact cola m f' (Nat.lt_of_lt_of_le (by decide : 0<29) (hd (by omega))) (.inr (hd (by omega)))
  · have hz' : z ≠ 0 := by omega
    simp only [Figura,hz',↓reduceIte] at f
    apply entrada hn m0 i d m (z-5) (by omega)
    rw [show 4+(z-5) = z-1 by omega]
    omega

def Llega (n x y p q h : Nat) : Prop :=
  (∀ i ≤ h, Marco n (iterar i x) (iterar i y)) ∧
  iterar h x = iterar h y ∧ p+peso h x=q+peso h y

theorem avanza {n x y p q h : Nat} (l : Llega n x y p q (h+1)) :
    Llega n (T x) (T y) (p+x%2) (q+y%2) h := by
  refine ⟨fun i hi => l.1 (i+1) (by omega),l.2.1,?_⟩
  have e := l.2.2
  rw [peso,peso] at e
  omega

theorem antes {n x y p q z c h : Nat} (l : Llega n x y p q h)
    (f : Figura z c x y p q) (hc : 0<c) : 0<h := by
  cases h with
  | zero =>
    simp only [Llega,iterar,peso,Nat.add_zero] at l
    unfold Figura at f
    split at f
    · omega
    · rw [show z-1=0 by omega] at f
      omega
  | succ => omega

theorem imposible {n x y p q h : Nat} (hn : 500 ≤ n) (r : Preso n x y p q)
    (l : Llega n x y p q h) : False := by
  induction h generalizing x y p q with
  | zero =>
    obtain ⟨_,_,f,hc,_⟩ := r
    have := antes l f hc
    omega
  | succ h ih =>
    exact ih (mantiene hn (l.1 0 (by omega)) (marcha x) (marcha y)
      (l.1 1 (by omega)) r) (avanza l)

#print axioms imposible
end Franjas
