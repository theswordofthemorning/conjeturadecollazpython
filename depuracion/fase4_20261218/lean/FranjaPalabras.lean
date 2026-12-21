import GiroMinimo

/- Palabras admisibles entre dos alturas y con cota de llegada.
   El recuento usa listas en el núcleo, sin enumerar los enteros. -/
namespace FranjaPalabras
open Salidas Reinicios

theorem inyectar {α β : Type} [DecidableEq β]
    (a : List α) (b : List β) (f : α → β) (ha : a.Nodup)
    (im : ∀ x∈a, f x ∈ b)
    (un : ∀ x∈a, ∀ y∈a, f x=f y → x=y) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    obtain ⟨hx,h⟩:=List.nodup_cons.mp ha
    have p:=im x (by simp)
    have e : ∀ y∈a, f y ∈ b.erase (f x) := by
      intro y hy
      have t : f y ≠ f x := by
        intro u
        exact hx ((un y (by simp [hy]) x (by simp) u) ▸ hy)
      exact (List.mem_erase_of_ne t).mpr (im y (by simp [hy]))
    have r:=ih _ h e (fun y hy z hz => un y (by simp [hy]) z (by simp [hz]))
    rw [List.length_erase_of_mem p] at r
    have pos : 0<b.length := by cases b <;> simp_all
    rw [List.length_cons]
    omega

def letras : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => x%2::letras n (T x)

theorem distancia {n x y : Nat} (h : letras n x=letras n y) :
    2^n ∣ x-y := by
  induction n generalizing x y with
  | zero => rw [Nat.pow_zero]; exact Nat.one_dvd _
  | succ n ih =>
    simp only [letras,List.cons.injEq] at h
    obtain ⟨e,g⟩:=h
    have q:=ih g
    have t : 2^n ∣ (x-y)/2 := by
      rcases Nat.mod_two_eq_zero_or_one x with c|c
      · rw [show T x-T y=(x-y)/2 by unfold T; split <;> split <;> omega] at q
        exact q
      rw [show T x-T y=3*((x-y)/2) by unfold T; split <;> split <;> omega] at q
      exact Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_left n (by decide : Nat.Coprime 2 3)) q
    obtain ⟨u,hu⟩:=t
    exact ⟨u,by rw [Nat.pow_succ',Nat.mul_assoc,←hu]; omega⟩

theorem distingue {n x y : Nat} (hx : x<2^n) (hy : y<2^n)
    (e : letras n x=letras n y) : x=y := by
  have a:=Nat.eq_zero_of_dvd_of_lt (distancia e) (by omega)
  have b:=Nat.eq_zero_of_dvd_of_lt (distancia e.symm) (by omega)
  omega

variable (prueba : Nat → Nat → Bool) (fin : Nat → Bool)

def codigos : Nat → Nat → Nat → List (List Nat)
  | 0,i,w => if prueba i w && fin w then [[]] else []
  | n+1,i,w => if prueba i w then
      ((codigos n (i+1) w).map (0::·)) ++
      ((codigos n (i+1) (w+1)).map (1::·)) else []

def cuenta : Nat → Nat → Nat → Nat
  | 0,i,w => if prueba i w && fin w then 1 else 0
  | n+1,i,w => if prueba i w then
      cuenta n (i+1) w + cuenta n (i+1) (w+1) else 0

theorem largo (n i w : Nat) :
    (codigos prueba fin n i w).length=cuenta prueba fin n i w := by
  induction n generalizing i w with
  | zero => rw [codigos,cuenta]; split <;> rfl
  | succ n ih =>
    rw [codigos,cuenta]
    split
    · rw [List.length_append,List.length_map,List.length_map,ih,ih]
    rfl

theorem usar {x n i w : Nat} (h : ∀ j≤n, prueba (i+j) (w+peso j x))
    (e : fin (w+peso n x)) :
    letras n x ∈ codigos prueba fin n i w := by
  have b : prueba i w := by simpa [peso] using h 0 (by omega)
  induction n generalizing i w x with
  | zero => simp [letras,codigos,b,show fin w=true by simpa [peso] using e]
  | succ n ih =>
    have a : ∀ j≤n, prueba (i+1+j) (w+x%2+peso j (T x)) := by
      intro j t
      rw [Nat.add_assoc w,←peso,show i+1+j=i+(j+1) by omega]
      exact h _ (by omega)
    have p : fin (w+x%2+peso n (T x)) := by rw [Nat.add_assoc,←peso]; exact e
    have y:=ih a p (by simpa [peso] using a 0 (by omega))
    rw [letras,codigos,ite_eq_left b,List.mem_append]
    rcases Nat.mod_two_eq_zero_or_one x with c|c
    · rw [c,Nat.add_zero] at y
      exact Or.inl (List.mem_map.mpr ⟨_,y,by rw [c]⟩)
    rw [c] at y
    exact Or.inr (List.mem_map.mpr ⟨_,y,by rw [c]⟩)

#print axioms distingue
#print axioms largo
#print axioms usar

theorem estricta (i x q : Nat) (h : x<2^i*q) :
    iterar i x < 3^peso i x*q := by
  induction i generalizing x q with
  | zero => simpa [iterar,peso] using h
  | succ i ih =>
    rw [iterar,peso,Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc]
    apply ih
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    rcases Nat.mod_two_eq_zero_or_one x with c|c
    · simp [T,c]; omega
    rw [c,Nat.pow_one,Nat.mul_left_comm (2^i)]
    simp [T,c]
    omega

theorem ultimo (x t : Nat) : 2^t*(iterar t x+1) ≤ 3^t*(x+1) := by
  induction t generalizing x with
  | zero => simp [iterar]
  | succ t ih =>
    have h : 2*(T x+1)≤3*(x+1) := by unfold T; split <;> omega
    rw [iterar,Nat.pow_succ',Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (ih (T x))) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h

def guarda (h H k t i w : Nat) : Bool :=
  2^i*2^(H-k)<3^w*2^(H-t) && 3^w*2^(H-t-1)<2^i*2^h

def llega (H d t w : Nat) : Bool := 2^t*2^(H-d)<3^t*3^w

def grupo (h H k d t : Nat) :=
  cuenta (guarda h H k t) (llega H d t) (H-t) 0 0

variable {h H k d t x : Nat}

def enFranja (h H k d x : Nat) : Prop :=
  (∀ i≤H, 2^(H-k)≤iterar i x ∧ iterar i x<2^h) ∧ 2^(H-d)≤iterar H x

theorem ficha (ht : t≤H)
    (menor : 2^(H-t-1)≤x) (mayor : x<2^(H-t)) (c : enFranja h H k d x) :
    letras (H-t) x ∈ codigos (guarda h H k t) (llega H d t) (H-t) 0 0 := by
  apply usar
  · intro i hi
    obtain ⟨a,b⟩:=c.1 i (by omega)
    have y:=estricta i x (2^(H-t-i)) (by rw [←Nat.pow_add, Nat.add_sub_of_le hi]; exact mayor)
    have u : 2^i*2^(H-k) < 3^peso i x*2^(H-t) := by
      refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a) ?_
      have z:=Nat.mul_lt_mul_of_pos_left y (Nat.pow_pos (by decide : 0<2) (n:=i))
      rw [Nat.mul_left_comm (2^i) (3^_),←Nat.pow_add, Nat.add_sub_of_le hi] at z
      exact z
    have v:=Nat.le_trans (Nat.mul_le_mul_left _ menor) (GiroMinimo.piso i x)
    have r:=Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (by decide : 0<2) (n:=i))
    simpa only [guarda,Nat.zero_add,Bool.and_eq_true,decide_eq_true_eq] using
      And.intro u (Nat.lt_of_le_of_lt v r)
  · have z:=estricta (H-t) x 1 (by simpa)
    rw [Nat.mul_one] at z
    have e:=(ultimo (iterar (H-t) x) t)
    rw [←sumar,Nat.sub_add_cancel ht] at e
    have v:=Nat.mul_le_mul_left (3^t) (show iterar (H-t) x+1≤3^peso (H-t) x from z)
    have r:=Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le c.2)
      (Nat.pow_pos (by decide : 0<2) (n:=t))
    simpa [llega] using Nat.lt_of_lt_of_le r (Nat.le_trans e v)

theorem cota_grupo (a : List Nat) (na : a.Nodup) (ht : t≤H)
    (ok : ∀ x∈a, 2^(H-t-1)≤x ∧ x<2^(H-t) ∧ enFranja h H k d x) :
    a.length ≤ grupo h H k d t := by
  unfold grupo
  rw [←largo]
  apply inyectar a _ (letras (H-t)) na
  · intro x hx
    obtain ⟨b,c,g⟩:=ok x hx
    exact ficha ht b c g
  exact fun x hx y hy e => distingue (ok x hx).2.1 (ok y hy).2.1 e

#print axioms cota_grupo
end FranjaPalabras
