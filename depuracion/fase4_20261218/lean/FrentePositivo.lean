import Diadica

/- Si la reserva de pares es pequeña, un resto positivo al otro
   lado de la banda no admite ninguna inversión de precio suficiente. -/
namespace FrentePositivo
open Salidas Reinicios PrecioLibre

theorem resto {l y D t : Nat} (p : 0<peso l y)
    (h : iterar l y = 3^peso l y*t+D) : 3^peso l y ≤ 2^l*D := by
  have a : 2^l*t≤y := by
    apply Nat.le_of_not_gt
    intro g
    have :=FranjaPalabras.estricta l y t g
    omega
  obtain ⟨b,v⟩:=alzar l (y-2^l*t) t
  rw [Nat.sub_add_cancel a,h] at b
  rw [Nat.sub_add_cancel a] at v
  rw [←v] at b
  have c : 0<y-2^l*t := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at v
    have r : ∀ i, peso i 0=0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => simp [peso,show T 0=0 by rfl,ih]
    rw [r] at v
    omega
  have q:=GiroMinimo.piso l (y-2^l*t)
  rw [←v, show iterar l (y-2^l*t)=D by omega] at q
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ c) q

theorem grande {j w n g : Nat} (a : 2^j≤3^w) (p : 0<n) :
    2^(j+n)*3^g < 3^(w+n+g) := by
  rw [Nat.pow_add 2, Nat.pow_add 3 (w+n), Nat.pow_add 3 w]
  have k : 2^n<3^n := by
    cases n with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ,Nat.pow_succ]
      have :=Nat.pow_le_pow_left (by decide : 2≤3) m
      have :=Nat.pow_pos (n:=m) (by decide : 0<3)
      omega
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ a) (Nat.mul_lt_mul_of_pos_left k (Nat.pow_pos (by decide))))
    (Nat.pow_pos (by decide))

theorem primer_caso {j w n g x d y D v : Nat}
    (a : 2^j≤3^w) (pos : 0<n) (r : D<3^g)
    (h : iterar d y=3^(n+g)*v+D) (p : peso d y≤n+g)
    (t : precio (j+n) (w+n+g) d (peso d y) x y) : False := by
  have l:=grande (n:=n) (g:=g) a pos
  have b:=t.1
  have c : 0<peso d y := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.pow_zero,Nat.mul_one] at b
    have u:=Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) b
    exact Nat.not_le_of_gt l (Nat.le_trans u (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by decide))))
  have q : 3^peso d y ≤ 2^d*D := by
    apply resto (t:=3^(n+g-peso d y)*v) c
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le p,h]
  have s:=Nat.le_trans b (Nat.mul_le_mul_left _ q)
  rw [Nat.mul_left_comm (2^(j+n))] at s
  have z:=Nat.le_of_mul_le_mul_left s (Nat.pow_pos (by decide))
  exact Nat.not_le_of_gt l (Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.le_of_lt r)))

theorem segundo_caso {j w n g x d y D v u c s : Nat}
    (prec : 3^u<2^(u+c+1)) (pares : j+c≤w+s) (largo : 2^(n+s)≤3^n)
    (pos : 0<n) (r : D<3^g) (h : iterar d y=3^(n+g)*v+D)
    (p : n+g≤peso d y) (b : peso d y≤w+n+g+u)
    (t : precio (j+n) (w+n+g) d (peso d y) x y) : False := by
  obtain ⟨f,E,k,e⟩:=Diadica.cortar p
  have l:=PrecioLibre.pares t b prec
  subst d
  rw [IntervaloVisita.suma,e] at l
  rw [sumar] at h
  have a:=UltimoImpar.tope f y
  have q:=resto (l:=E) (y:=iterar f y) (t:=v) (D:=D)
    (by omega) (by rw [e]; exact h)
  rw [e,Nat.pow_add] at q
  have y' : 2^E≤3^n := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by omega)) largo
  exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (n:=E) (by decide : 0<2)))
    (Nat.mul_le_mul_right _ y')) q

theorem evita {j w n g x D v u c s : Nat}
    (a : 2^j≤3^w) (prec : 3^u<2^(u+c+1)) (pares : j+c≤w+s)
    (largo : 2^(n+s)≤3^n) (pos : 0<n) (r : D<3^g) :
    ¬pase (j+n) (w+n+g) u x (3^(n+g)*v+D) := by
  rintro ⟨d,y,h,b,t⟩
  rcases Nat.le_total (peso d y) (n+g) with p|p
  · exact primer_caso a pos r h p t
  exact segundo_caso prec pares largo pos r h p b t

#print axioms resto
#print axioms evita
end FrentePositivo
