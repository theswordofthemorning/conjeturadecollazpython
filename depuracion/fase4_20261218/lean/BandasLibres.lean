import FinDeRacha

/- Una banda libre excluye los dos cierres. El control de la banda en
   el representante se conserva para cada traslado con tritos fijos. -/
namespace BandasLibres
open Salidas Reinicios PrecioLibre UnSigno FinDeRacha

def banda (h Z V : Nat) : Prop :=
  ∃ M, 1≤M ∧ M≤2^h ∧ V+M=3^h*(Z+1)

def libre (j w u x Z : Nat) : Prop :=
  ∀ h V, banda h Z V → ¬pase j (w+h) u x V

def reserva (x Z w : Nat) : Prop :=
  ∀ y d h, 0<y → banda h Z (iterar d y) →
    x≤y ∧ (y*3^w<2^16*(Z+1) → 2^16*3^peso d y≤2^d*3^(w+h))

theorem intervalo {h Z V : Nat} :
    banda h Z V ↔ 3^h*(Z+1)≤V+2^h ∧ V<3^h*(Z+1) := by
  constructor
  · rintro ⟨M,a,b,e⟩
    omega
  rintro ⟨a,b⟩
  exact ⟨3^h*(Z+1)-V,by omega,by omega,by omega⟩

theorem no_cierre {j w u x Z : Nat} (h : libre j w u x Z) (r : Z%3≠0) : ¬cierre j w u x Z := by
  rintro (a | ⟨_,b⟩)
  · exact h 0 Z (by rw [intervalo]; simp) a
  exact h 1 _ (by rw [intervalo]; unfold derecha; simp only [Nat.pow_one]; omega) b

theorem cero (n : Nat) : iterar n 0=0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem representante {x w Z : Nat} (p : reserva x Z w) (z : 0<Z) (u : Nat) :
    libre 16 w u x Z := by
  rintro h V a ⟨d,y,eq,_,g,e⟩
  subst V
  have b:=(intervalo.mp a).2
  have l : 0<y := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [cero] at a
    have f:=(intervalo.mp a).1
    have t:=Nat.pow_le_pow_left (by decide : 2≤3) h
    have v:=Nat.mul_pos (Nat.pow_pos (n:=h) (by decide : 0<3)) z
    rw [Nat.mul_add,Nat.mul_one] at f
    omega
  have a':=p y d h l a
  have r : y*3^w<2^16*(Z+1) := by
    have i:=Nat.lt_of_le_of_lt (GiroMinimo.piso d y)
      (Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (by decide)))
    have t:=Nat.mul_le_mul_right (Z+1) g
    rw [Nat.pow_add, Nat.mul_assoc (2^d),Nat.mul_assoc (3^w),
        Nat.mul_assoc (2^16)] at t
    apply Nat.lt_of_mul_lt_mul_left (a:=3^peso d y)
    rw [←Nat.mul_assoc (3^peso d y),Nat.mul_left_comm (3^peso d y) (2^16)]
    have q:=Nat.mul_lt_mul_of_pos_right i (Nat.pow_pos (n:=w) (by decide : 0<3))
    rw [Nat.mul_assoc (2^d),Nat.mul_comm (3^h * (Z+1)) (3^w)] at q
    exact Nat.lt_of_lt_of_le q t
  exact Nat.not_lt_of_ge a'.1 (e (Nat.le_antisymm g (a'.2 r)))

theorem traslada {j w u x Z : Nat} (s : libre j w u x Z) (q : Nat) :
    libre j w u (x+2^j*(3^u*q)) (Z+3^(w+u)*q) := by
  intro h v a p
  obtain ⟨M,m,t,e⟩:=a
  have l:=Nat.le_trans t (Nat.pow_le_pow_left (by decide : 2≤3) h)
  have r : v+M=3^h*(Z+1)+3^(w+h+u)*q := by
    rw [e,show w+h+u=h+(w+u) by omega,Nat.pow_add 3 h,Nat.mul_assoc,
        ←Nat.mul_add, Nat.add_right_comm Z]
  have y:=Nat.mul_le_mul_left (3^h) (show 1≤Z+1 by omega)
  rw [Nat.mul_one] at y
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le (by omega : 3^(w+h+u)*q≤v)
  rw [Nat.add_comm] at hz
  rw [hz,PrecioLibre.clase] at p
  exact s h _ ⟨M,m,t,by omega⟩ p

#print axioms representante
#print axioms traslada
#print axioms no_cierre

theorem retrocede {U Z h : Nat} (p : Z%2=1) (t : banda h (T Z) (T U)) :
    banda (h+1-U%2) Z U := by
  have g : 2*(T Z+1)=3*(Z+1) := by unfold T; split <;> omega
  rw [intervalo] at *
  have d : 2*(3^h*(T Z+1))=3^(h+1)*(Z+1) := by
    rw [Nat.mul_left_comm,g,Nat.pow_succ,Nat.mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one U with b|b
  · have e : 2*T U=U := by unfold T; split <;> omega
    rw [b,Nat.sub_zero,Nat.pow_succ 2]
    omega
  have e : 2*T U=3*U+1 := by unfold T; split <;> omega
  rw [b,Nat.add_sub_cancel]
  rw [@Nat.pow_succ' 3 h,Nat.mul_assoc] at d
  omega

theorem alto {j w : Nat} (a : 2^j<3^w) : 2^(j+1)<3^(w+1) := by
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

theorem uno {j w u x Z : Nat} (s : libre j w u x Z)
    (a : 2^j<3^w) (p : Z%2=1) : libre (j+1) (w+1) u x (T Z) := by
  rintro h V t ⟨d,y,r,b,k⟩
  subst V
  cases d with
  | zero =>
    have q:=k.1
    simp only [peso,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at q
    exact Nat.not_le_of_gt (alto a) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by omega)) q)
  | succ d =>
    rw [sumar] at t
    change banda h (T Z) (T (iterar d y)) at t
    have q:=retrocede p t
    have e : peso (d+1) y = peso d y+iterar d y%2 := by
      rw [IntervaloVisita.suma]
      simp [peso]
    rw [e] at b k
    apply s _ _ q
    let v:=iterar d y%2
    refine ⟨d,y,rfl,by omega,?_⟩
    apply (precio_mas (m:=1) (b:=v)).mp
    rw [show w+(h+1-iterar d y%2)+v=w+1+h by unfold v; omega]
    exact k

theorem unos {j w u x Z n : Nat} (s : libre j w u x Z)
    (a : 2^j<3^w) (p : peso n Z=n) :
    libre (j+n) (w+n) u x (iterar n Z) := by
  induction n generalizing j w Z with
  | zero => exact s
  | succ n ih =>
    rw [peso] at p
    have := UltimoImpar.tope n (T Z)
    rw [show j+n.succ=j+1+n by omega,show w+n.succ=w+1+n by omega, iterar]
    exact ih (uno s a (by omega)) (alto a) (by omega)

#print axioms retrocede
#print axioms unos
end BandasLibres
