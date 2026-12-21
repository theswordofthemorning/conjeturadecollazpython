import BandasLibres

/- Codex B. En cualquier pase se puede escoger el menor reloj.
   Sus prefijos dan un piso de peso y un aviso sobre el próximo signo. -/
namespace CodexBMinimo
open Salidas Reinicios PrecioLibre UnSigno

def testigo (j v u x V d y : Nat) : Prop :=
  iterar d y=V ∧ peso d y≤v+u ∧ precio j v d (peso d y) x y

structure minimo (j v u x V d y : Nat) : Prop where
  vale : testigo j v u x V d y
  corto : ∀ t<d, ∀ z, iterar t z=V → peso t z≤v+u →
    2^j*3^peso t z ≤ 2^t*3^v

theorem elegir {j v u x V : Nat} (p : pase j v u x V) :
    ∃ d y, minimo j v u x V d y := by
  obtain ⟨d,y,h⟩:=p
  change testigo j v u x V d y at h
  induction d using Nat.strongRecOn generalizing y with
  | ind d ih =>
    by_cases g : ∃ t<d, ∃ z, testigo j v u x V t z
    · obtain ⟨t,a,z,b⟩:=g
      exact ih t a z b
    refine ⟨d,y,h,?_⟩
    intro t ht z e w
    apply Nat.le_of_not_gt
    intro q
    exact g ⟨t,ht,z,e,w,Nat.le_of_lt q,fun eq => False.elim (Nat.ne_of_lt q eq)⟩

theorem recorta {j v u x V d y i k : Nat} (h : minimo j v u x V d y)
    (hi : 0<i) (e : i+k=d) :
    2^j*3^peso k (iterar i y) ≤ 2^k*3^v := by
  apply h.corto k (by omega)
  · rw [←sumar,e,h.vale.1]
  have a:=h.vale.2.1
  rw [←e,IntervaloVisita.suma] at a
  omega

theorem arranque {j v u x V d y : Nat} (h : minimo j v u x V d y)
    (g : 2^j<3^v) :
    0<d ∧ y%2=1 ∧ 2*(2^j*3^peso d y)≤3*(2^d*3^v) := by
  have p:=h.vale.2.2.1
  cases d with
  | zero =>
    simp only [Nat.pow_zero,peso,Nat.one_mul,Nat.mul_one] at p
    omega
  | succ d =>
    have a:=recorta (i:=1) (k:=d) h (by decide) (by omega)
    change 2^j*3^peso d (T y)≤2^d*3^v at a
    have pos:=Nat.mul_pos (Nat.two_pow_pos d) (Nat.pow_pos (n:=v) (by decide : 0<3))
    rw [@Nat.pow_succ' 2 d,Nat.mul_assoc,peso] at p
    have par : y%2=1 := by
      by_cases r : y%2=0
      · rw [r,Nat.zero_add] at p
        omega
      omega
    refine ⟨by omega,par,?_⟩
    rw [peso,par,Nat.add_comm 1,Nat.pow_succ 3,@Nat.pow_succ' 2 d,
        Nat.mul_assoc 2 (2^d),←Nat.mul_assoc (2^j)]
    omega

theorem pesaIzquierda {z i : Nat} (s : signo z i 0) :
    peso (i+1) (izquierda z)=peso (i+1) z+1 := by
  induction i generalizing z with
  | zero =>
    have a : z%3=1 := s.1.1
    have b : z%2=0 := s.2
    simp only [peso,izquierda]
    omega
  | succ i ih =>
    have p : z%3=2 := s.1.2 0 (by omega)
    have e:=desde_dos z p
    have q : signo (T z) i 0 :=
      ⟨⟨s.1.1,fun t ht=>s.1.2 (t+1) (by omega)⟩,s.2⟩
    change izquierda z%2+peso (i+1) (T (izquierda z))=z%2+peso (i+1) (T z)+1
    rw [e.1,e.2.2.1,ih q,Nat.add_assoc]

theorem baja {z i k : Nat} (s : signo z i 0) (l : i<k) :
    iterar k (izquierda z)=iterar k z ∧ peso k (izquierda z)=peso k z+1 := by
  obtain ⟨b,e⟩:=Nat.exists_eq_add_of_le (show i+1≤k by omega)
  have c : iterar (i+1) (izquierda z)=iterar (i+1) z:=coincide s
  rw [e,sumar,sumar (i+1) b z,IntervaloVisita.suma,IntervaloVisita.suma (i+1) b z,
      c,pesaIzquierda s]
  omega

/-- Al activarse la desigualdad estricta, el primer resto 1 del sufijo
    no admite bit cero antes del final del visitante. -/
theorem aviso {j v u x V d y i k : Nat} (h : minimo j v u x V d y)
    (hi : 0<i) (e : i+k=d)
    (c : 2^k*3^v < 2^j*3^(peso k (iterar i y)+1)) :
    ∀ b<k, ¬signo (iterar i y) b 0 := by
  intro b l s
  have pos : 0<peso i y := by
    have a:=h.vale.2.2.1
    have r:=recorta h hi e
    rw [←e,Nat.pow_add,IntervaloVisita.suma] at a
    by_cases z : peso i y=0
    · rw [z,Nat.zero_add,Nat.mul_assoc] at a
      have f : 1<2^i:=Nat.one_lt_two_pow (by omega)
      have t:=Nat.mul_lt_mul_of_pos_right f
        (Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos (n:=v) (by decide : 0<3)))
      rw [Nat.one_mul] at t
      omega
    omega
  obtain ⟨a,m⟩:=baja s l
  have t:=h.corto k (by omega) (izquierda (iterar i y)) (by rw [a,←sumar,e,h.vale.1])
  have l0:=h.vale.2.1
  rw [←e,IntervaloVisita.suma] at l0
  rw [m] at t
  exact Nat.not_lt_of_ge (t (by omega)) c

#print axioms elegir
#print axioms recorta
#print axioms arranque
#print axioms aviso
end CodexBMinimo
