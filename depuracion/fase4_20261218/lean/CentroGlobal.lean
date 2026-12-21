import CodexBEnergia

/- Partir del visitante mínimo de Codex B y separar sus últimos
   W+h+2 impares. Se mantienen tanto el precio como el aviso de signo. -/
set_option exponentiation.threshold 512
namespace CentroGlobal
open Salidas Reinicios PrecioLibre BandasLibres UnSigno

theorem partir {n z p : Nat} (h : 0<p) (b : p≤peso n z) :
    ∃ l d, l+d=n ∧ 0<d ∧ iterar l z%2=1 ∧ peso d (iterar l z)=p := by
  induction n generalizing z with
  | zero => simp [peso] at b; omega
  | succ n ih =>
    by_cases a : p≤peso n (T z)
    · obtain ⟨l,d,e,f,g,t⟩:=ih a
      exact ⟨l+1,d,by omega,f,g,t⟩
    have e : peso (n+1) z=p ∧ z%2=1 := by rw [peso] at *; omega
    exact ⟨0,n+1,by omega,by omega,e.2,e.1⟩

structure Centro (v i y : Nat) : Prop where
  impar : y%2=1
  cuenta : peso (393+i) y=v+2
  piso : ∀ j≤393+i, 2^389*9*2^j≤2^(393+i)*3^peso j y
  aviso : ∀ j≤393+i, 2^(393+i)*3^peso j y<3*(2^389*9*2^j) →
    ∀ b<393+i-j, ¬signo (iterar j y) b 0

theorem proporcion {n v u x V z l d : Nat}
    (m : CodexBMinimo.minimo 389 v u x V n z)
    (g : 0<l) (e : l+d=n) (p : peso d (iterar l z)=v+2)
    (j k : Nat) (r : j+k=d) :
    2^389*9*2^j≤2^d*3^peso j (iterar l z) ∧
    (2^d*3^peso j (iterar l z)<3*(2^389*9*2^j) →
      ∀ b<k, ¬signo (iterar j (iterar l z)) b 0) := by
  have d0 : l+j+k=n := by omega
  have c:=CodexBMinimo.recorta m (by omega : 0<l+j) d0
  have q:=CodexBMinimo.aviso m (by omega : 0<l+j) d0
  rw [sumar] at c q
  have t : peso j (iterar l z)+peso k (iterar j (iterar l z))=v+2 := by
    rw [←IntervaloVisita.suma,r,p]
  have eq1 : (2^j*3^peso j (iterar l z))*(2^389*3^peso k (iterar j (iterar l z))) =
      2^389*9*2^j*3^v := by
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add 3,t,Nat.pow_add 3 v]
    change 2^j*2^389*(3^v*9)=_
    ac_rfl
  have eq2 : (2^j*3^peso j (iterar l z))*(2^k*3^v) =
      2^d*3^peso j (iterar l z)*3^v := by
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add,r,Nat.mul_assoc]
  constructor
  · have u0:=Nat.mul_le_mul_left (2^j*3^peso j (iterar l z)) c
    rw [eq1,eq2] at u0
    exact Nat.le_of_mul_le_mul_right u0 (Nat.pow_pos (by decide))
  intro h
  apply q
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j*3^peso j (iterar l z))
  rw [eq2,@Nat.pow_succ' 3 (peso k (iterar j (iterar l z))),Nat.mul_left_comm (2^389) 3,
    Nat.mul_left_comm (2^j*3^peso j (iterar l z)) 3,eq1,←Nat.mul_assoc 3]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

theorem centro {v u x V n z l i : Nat}
    (m : CodexBMinimo.minimo 389 v u x V n z)
    (g : 0<l) (e : l+(393+i)=n) (a : iterar l z%2=1)
    (p : peso (393+i) (iterar l z)=v+2) :
    Centro v i (iterar l z) := by
  refine ⟨a,p,?_,?_⟩
  · intro j h
    exact (proporcion m g e p j (393+i-j) (Nat.add_sub_of_le h)).1
  intro j h
  exact (proporcion m g e p j (393+i-j) (Nat.add_sub_of_le h)).2

theorem cortar {v u x V : Nat}
    (s : ¬pase 389 v 16 x V) (q : pase 389 v u x V) :
    ∃ z l i, Centro v i (iterar l z) ∧ 15≤peso l z ∧
      CodexBMinimo.minimo 389 v u x V (l+(393+i)) z := by
  obtain ⟨n,z,m⟩:=CodexBMinimo.elegir q
  have t : v+16<peso n z := Nat.lt_of_not_ge (fun k=>
    s ⟨n,z,m.vale.1,k,m.vale.2.2⟩)
  obtain ⟨l,d,e,_,r,p⟩:=partir (by omega : 0<v+2)
    (show v+2≤peso n z by omega)
  have b:=UltimoImpar.tope l z
  have a : 15≤peso l z := by rw [←e,IntervaloVisita.suma,p] at t; omega
  have g : 393≤d := by
    apply Nat.le_of_not_gt
    intro h
    have u : 2^d < 2^389*9 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : d≤392)) (by decide +kernel)
    have v0 : 2^d*3^v < 2^389*3^peso d (iterar l z) := by
      rw [p,Nat.pow_add 3,Nat.mul_comm (3^v),←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (by decide))
    exact s ⟨d,_,by rw [←sumar,e,m.vale.1],by omega,
      Nat.le_of_lt v0,fun f=>False.elim (Nat.ne_of_lt v0 f)⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le g
  subst n
  exact ⟨z,l,i,centro m (by omega) rfl r p,a,m⟩

theorem carga {v i y : Nat} (c : Centro v i y) (j : Nat) (h : j≤393+i) :
    2*((2^389*9)*CodexBEnergia.A j y) ≤
    (j-peso j y)*(2^(393+i)*3^peso j y) := by
  induction j with
  | zero => simp [CodexBEnergia.A]
  | succ j ih =>
    have l:=ih (by omega)
    have x:=UltimoImpar.tope j y
    have a:=c.piso (j+1) h
    rw [CodexBEnergia.siguiente] at a ⊢
    rw [CodexBEnergia.A]
    split
    next b =>
      rw [b,Nat.add_zero (peso j y)] at a ⊢
      rw [Nat.pow_succ 2 j] at a
      rw [show j+1-peso j y=j-peso j y+1 by omega,Nat.add_mul,Nat.one_mul,
        Nat.mul_add,Nat.mul_add]
      apply Nat.add_le_add l
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) a
    next b =>
      have f : iterar j y%2=1 := by omega
      rw [f,Nat.add_sub_add_right,@Nat.pow_succ' 3 (peso j y),Nat.mul_left_comm (2^(393+i)) 3,
        Nat.mul_left_comm (j-peso j y) 3,Nat.mul_left_comm (2^389*9) 3,Nat.mul_left_comm 2 3]
      exact Nat.mul_le_mul_left _ l

theorem energia {v i y : Nat} (c : Centro v i y) (b : 248≤v) :
    2*((2^389*9)*CodexBEnergia.A (393+i) y) ≤
    (143+i)*(2^(393+i)*3^peso (393+i) y) := by
  apply Nat.le_trans (carga c (393+i) (Nat.le_refl _))
  exact Nat.mul_le_mul_right _ (by have :=c.cuenta; omega)

#print axioms cortar
#print axioms energia

theorem simplificar (v k p i : Nat) :
    2^(k+(393+i))*3^v = (2^389*3^v)*2^(4+i+k) ∧
    2^389*3^(p+(v+2)) = (2^389*3^v)*3^(2+p) := by
  rw [show k+(393+i)=389+(4+i+k) by omega,Nat.pow_add 2 389,
    show p+(v+2)=v+(2+p) by omega,Nat.pow_add 3 v]
  constructor <;> ac_rfl

theorem prefijo {v i y l : Nat} (c : Centro v i (iterar l y))
    (j k : Nat) (e : j+k=l) :
    peso (k+(393+i)) (iterar j y)=peso k (iterar j y)+(v+2) := by
  rw [IntervaloVisita.suma,←sumar,e,c.cuenta]

theorem condicion {v i z l x V u : Nat}
    (c : Centro v i (iterar l z))
    (m : CodexBMinimo.minimo 389 v u x V (l+(393+i)) z)
    (j k : Nat) (h : 0<j) (e : j+k=l) :
    3^(2+peso k (iterar j z))≤2^(4+i+k) ∧
    (2^(4+i+k)<3*3^(2+peso k (iterar j z)) →
      ∀ a<k+(393+i), ¬signo (iterar j z) a 0) := by
  have f : j+(k+(393+i))=l+(393+i) := by omega
  have p:=CodexBMinimo.recorta m h f
  have q:=CodexBMinimo.aviso m h f
  obtain ⟨s,t⟩:=simplificar v k (peso k (iterar j z)) i
  rw [prefijo c j k e,s,t] at p
  refine ⟨Nat.le_of_mul_le_mul_left p
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))),?_⟩
  intro a
  apply q
  rw [prefijo c j k e,s,@Nat.pow_succ' 3 (peso k (iterar j z)+(v+2)),
      Nat.mul_left_comm (2^389) 3,t,Nat.mul_left_comm 3]
  exact Nat.mul_lt_mul_of_pos_left a (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem destino {v i z l x V u : Nat}
    (c : Centro v i (iterar l z))
    (m : CodexBMinimo.minimo 389 v u x V (l+(393+i)) z) :
    2^(4+i+l)≤3^(2+peso l z) := by
  have p:=m.vale.2.2.1
  obtain ⟨s,t⟩:=simplificar v l (peso l z) i
  rw [IntervaloVisita.suma,c.cuenta,s,t] at p
  exact Nat.le_of_mul_le_mul_left p
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

def malo (z d : Nat) := ∃ b<d, signo z b 0

theorem invertir {z d : Nat} :
    malo z (d+1) ↔ z%3=1 ∧ z%2=0 ∨ z%3=2 ∧ malo (T z) d := by
  constructor
  · rintro ⟨b,h,⟨e,g⟩,c⟩
    cases b with
    | zero => exact Or.inl ⟨e,c⟩
    | succ b =>
      exact Or.inr ⟨g 0 (by omega),b,by omega,⟨e,fun j l=>g (j+1) (by omega)⟩,c⟩
  rintro (⟨a,b⟩|⟨a,b,h,⟨e,g⟩,c⟩)
  · exact ⟨0,by omega,⟨a,fun _ h=>by omega⟩,b⟩
  refine ⟨b+1,by omega,⟨e,?_⟩,c⟩
  intro j l
  cases j with
  | zero => exact a
  | succ j => exact g j (by omega)

#print axioms condicion
#print axioms destino
#print axioms invertir
end CentroGlobal
