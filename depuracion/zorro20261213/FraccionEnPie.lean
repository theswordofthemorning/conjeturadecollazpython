/- Conteo de palabras en las que todas las pendientes conservan el origen.
   La altura de partida es 3^w / 2^h. -/
import AntesDeBajar
namespace RamaImpar.Fraccion
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] peso iterar T

def vivas (h w : Nat) : Nat → Nat
  | 0 => if 2^h≤3^w then 1 else 0
  | k+1 => if 2^h≤3^w then vivas (h+1) w k + vivas (h+1) (w+1) k else 0

theorem domina {h w g v : Nat} (a : 2^g*3^w≤2^h*3^v) (k : Nat) :
    vivas h w k ≤ vivas g v k := by
  induction k generalizing h w g v with
  | zero =>
    by_cases b : 2^h≤3^w
    · have c : 2^g≤3^v := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=h))
        rw [Nat.mul_comm (2^h) (2^g)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ b) a
      simp [vivas,b,c]
    · simp [vivas,b]
  | succ k ih =>
    by_cases b : 2^h≤3^w
    · have c : 2^g≤3^v := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=h))
        rw [Nat.mul_comm (2^h) (2^g)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ b) a
      rw [vivas,if_pos b,vivas,if_pos c]
      apply Nat.add_le_add
      · apply ih
        rw [Nat.pow_succ',Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc 2 (2^h)]
        exact Nat.mul_le_mul_left 2 a
      · apply ih
        rw [Nat.pow_succ 3 w,Nat.pow_succ 3 v,Nat.pow_succ',Nat.pow_succ']
        rw [Nat.mul_assoc, Nat.mul_assoc 2 (2^h),←Nat.mul_assoc (2^g),←Nat.mul_assoc (2^h)]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 3 a)
    · simp [vivas,b]

theorem quitaUna (h w k : Nat) : vivas h w (k+1) ≤ 2*vivas h w k := by
  induction k generalizing h w with
  | zero =>
    have uno (g v : Nat) : vivas g v 0≤1 := by rw [vivas]; split <;> omega
    rw [vivas]
    rw [vivas]
    split
    · have := uno (h+1) w
      have := uno (h+1) (w+1)
      omega
    · omega
  | succ k ih =>
    rw [vivas]
    conv => rhs; rw [vivas]
    split
    · have := ih (h+1) w
      have := ih (h+1) (w+1)
      omega
    · omega

theorem quita (h w d k : Nat) : vivas h w (k+d) ≤ 2^d*vivas h w k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (quitaUna _ _ _) (Nat.mul_le_mul_left _ ih)

theorem sigueImpar {h w : Nat} (a : 2^h≤3^w) (k : Nat) :
    vivas (h+1) (w+1) k ≤ vivas h w (k+1) := by
  conv => rhs; rw [vivas, if_pos a]
  omega

theorem sube {h w : Nat} (a : 2^h≤3^w) : 2^(h+1)≤3^(w+1) := by
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

theorem sigueRacha {h w : Nat} (a : 2^h≤3^w) (k t : Nat) :
    vivas (h+t) (w+t) k ≤ vivas h w (k+t) := by
  induction t generalizing h w with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [←Nat.add_assoc h,←Nat.add_assoc w,Nat.add_right_comm h t 1,Nat.add_right_comm w t 1,←Nat.add_assoc k]
    exact Nat.le_trans (ih (sube a)) (sigueImpar a _)

theorem unaViva {h w : Nat} (a : 2^h≤3^w) (k : Nat) : 1≤vivas h w k := by
  induction k generalizing h w with
  | zero => simp [vivas,a]
  | succ k ih => exact Nat.le_trans (ih (sube a)) (sigueImpar a _)

theorem compara {h w g v t : Nat} (a : 2^g≤3^v)
    (b : 2^(g+t)*3^w≤2^h*3^(v+t)) (d k : Nat) :
    vivas h w (k+d) ≤ 2^(d+t)*vivas g v k := by
  rw [Nat.pow_add,Nat.mul_assoc]
  apply Nat.le_trans (quita _ _ _ _)
  apply Nat.mul_le_mul_left
  by_cases l : t≤k
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,Nat.add_comm t]
    apply Nat.le_trans (quita _ _ _ _)
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (domina b j) (sigueRacha a _ _)
  · have u : vivas h w 0≤vivas g v k := by
      apply Nat.le_trans _ (unaViva a _)
      rw [vivas]
      split <;> omega
    have p := quita h w k 0
    rw [Nat.zero_add] at p
    exact Nat.le_trans p (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) u)

/- En cada nodo se desdobla el parámetro de la progresión en par e impar.
   Se cuentan las hojas que admiten Directa desde el primer término. -/
open Classical in
noncomputable def enlazadas (n h : Nat) : Nat → Nat
  | 0 => if 2^h≤3^peso h n ∧ Directa n h then 1 else 0
  | k+1 => if 2^h≤3^peso h n then
      enlazadas n (h+1) k + enlazadas (n+9*2^h) (h+1) k else 0

theorem pesos (n h : Nat) :
    (peso (h+1) n=peso h n ∧ peso (h+1) (n+9*2^h)=peso h n+1) ∨
    (peso (h+1) n=peso h n+1 ∧ peso (h+1) (n+9*2^h)=peso h n) := by
  obtain ⟨a,b⟩ := alzarNueve h n 1
  simp only [Nat.mul_one] at a b
  rw [(AlturaVecinas.ultimo _ _).2,(AlturaVecinas.ultimo _ (n+_)).2,b,a,
      Nat.add_mod (iterar h n),imparTres]
  omega

theorem coincide {n h : Nat} (p : 0<n) (v : Directa n h) (k : Nat) :
    enlazadas n h k = vivas h (peso h n) k := by
  induction k generalizing n h with
  | zero => simp [enlazadas,vivas,v]
  | succ k ih =>
    rw [enlazadas,vivas]
    have v1 := subeF p v 1
    rw [Nat.mul_one] at v1
    rw [ih p (avanza v 1),ih (by omega) (avanza v1 1)]
    rcases pesos n h with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
    rw [Nat.add_comm (vivas _ _ _)]

theorem rama {r h d i : Nat} (l : i<2^d)
    (b : ∀ j, j≤d → 2^(h+j)≤3^peso (h+j) (r+9*2^h*i)) (k : Nat) :
    enlazadas (r+9*2^h*i) (h+d) k ≤ enlazadas r h (k+d) := by
  induction d generalizing r h i with
  | zero =>
    have e : i=0 := by simp at l; omega
    simp [e]
  | succ d ih =>
    have a := b 0 (by omega)
    rw [Nat.add_zero,(alzarNueve _ _ _).2] at a
    rw [Nat.pow_succ] at l
    have c : i/2<2^d := by omega
    rw [←Nat.add_assoc k]
    conv => rhs; rw [enlazadas, if_pos a]
    let z := r+9*2^h*(i%2)
    have e : r+9*2^h*i=z+9*2^(h+1)*(i/2) := by
      unfold z
      rw [Nat.pow_succ,←Nat.mul_assoc 9, Nat.mul_assoc (9*2^h) 2,
          Nat.add_assoc r,←Nat.mul_add,Nat.mod_add_div]
    have f : ∀ j, j≤d → 2^(h+1+j)≤3^peso (h+1+j) (z+9*2^(h+1)*(i/2)) := by
      intro j u
      rw [←e,show h+1+j=h+(j+1) by omega]
      exact b _ (by omega)
    rw [e,show h+(d+1)=h+1+d by omega]
    apply Nat.le_trans (ih c f)
    unfold z
    rcases Nat.mod_two_eq_zero_or_one i with u|u <;> simp [u]

theorem fraccion {r h d i t : Nat} (l : i<2^d) (p : 0<r+9*2^h*i)
    (b : ∀ j, j≤d → 2^(h+j)≤3^peso (h+j) (r+9*2^h*i))
    (v : Directa (r+9*2^h*i) (h+d))
    (a : 2^(h+d+t)*3^peso h r≤2^h*3^(peso (h+d) (r+9*2^h*i)+t))
    (k : Nat) :
    vivas h (peso h r) (k+d) ≤ 2^(d+t)*enlazadas r h (k+d) := by
  have c := rama l b k
  rw [coincide p v] at c
  exact Nat.le_trans (compara (b d (Nat.le_refl _)) a d k) (Nat.mul_le_mul_left _ c)

#print axioms domina
#print axioms compara
#print axioms coincide
#print axioms rama
#print axioms fraccion
end RamaImpar.Fraccion
