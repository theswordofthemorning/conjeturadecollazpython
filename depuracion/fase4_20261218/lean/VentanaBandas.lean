import Diadica

/- Reducir infinitas bandas a la ventana en peso efectivo.
   No se acota h de antemano. -/
namespace VentanaBandas
open Salidas Reinicios PrecioLibre BandasLibres IntervaloVisita

theorem potencia (d p : Nat) (a : 2*p≤d) :
    (6+d)*3^p ≤ 6*2^d := by
  have e : (6+2*p)*3^p ≤ 6*2^(2*p) := by
    clear a
    induction p with
    | zero => decide
    | succ p ih =>
      rw [Nat.add_mul] at ih
      rw [Nat.mul_succ 2 p,Nat.pow_succ,Nat.pow_add 2 (2*p) 2]
      rw [←Nat.add_assoc, Nat.add_mul, ←Nat.mul_assoc, ←Nat.mul_assoc, Nat.add_mul, ←Nat.mul_assoc 6] <;> omega
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le a
  clear a
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [←Nat.add_assoc (2*p) k 1,Nat.pow_succ,
        show 6+(2*p+k+1)=(6+(2*p+k))+1 by omega,Nat.add_mul]
    have h:=Nat.le_trans (Nat.le_mul_of_pos_left (3^p) (by omega : 0<6+(2*p+k))) ih
    omega

theorem banda_baja {h Z V : Nat} (g : banda h Z V) :
    3^h*Z≤V ∧ V<3^h*(Z+1) := by
  have b:=intervalo.mp g
  rw [Nat.mul_add,Nat.mul_one] at b ⊢
  have :=Nat.pow_le_pow_left (by decide : 2≤3) h
  omega

theorem limite {x Z d p y : Nat} (z : x≤Z) (a : 0<y) (m : y<x)
    (b : 3*(2^d*Z) ≤ 3^p*(3*y+d)) : d<2*p := by
  apply Nat.lt_of_not_ge
  intro t
  have h : 3^p*(2*(3*y+d))<3^p*((6+d)*Z) := by
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [Nat.add_mul]
    have :=Nat.mul_le_mul_left d (by omega : 2≤Z)
    omega
  have g:=Nat.le_trans (Nat.mul_le_mul_right Z (potencia d p t))
    (Nat.le_refl _)
  rw [Nat.mul_comm (6+d),Nat.mul_assoc,Nat.mul_assoc] at g
  have e:=Nat.mul_le_mul_left 2 b
  rw [Nat.mul_left_comm 2 (3^p)] at e
  exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le h g) (by omega)

theorem cancelar {d x Z V h y : Nat} (b : banda h Z V)
    (c : llega x V (peso d y) d y)
    (l : breve x V (peso d y) d) (z : x≤Z) :
    ∃ p, peso d y=h+p ∧ d<2*p ∧
      3*(2^d*Z)≤3^p*(3*y+d) ∧
      (3*y+1)*3^p<3*(2^d*(Z+1)) := by
  have k:=Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (2^d)
    (banda_baja b).1)) (techo c l)
  rw [Nat.mul_left_comm (2^d),Nat.mul_left_comm 3 (3^h)] at k
  have e:=Nat.le_trans k (Nat.mul_le_mul_left (3^peso d y)
    (Nat.add_le_add_left (UltimoImpar.tope d y) (3*y)))
  let p:=peso d y-h
  have i:=Nat.le_trans e (Nat.mul_le_mul_right (3*y+d)
    (Nat.pow_le_pow_right (by decide : 0<3) (show peso d y≤h+p by unfold p; omega)))
  rw [Nat.pow_add 3 h p,Nat.mul_assoc (3^h)] at i
  have l0:=Nat.le_of_mul_le_mul_left i (Nat.pow_pos (by decide))
  have a:=limite z c.1 c.2.1 l0
  have y0 : peso d y=h+p := by unfold p at *; omega
  have z0:=Nat.le_trans z (Nat.le_trans (Nat.le_mul_of_pos_left Z
    (Nat.pow_pos (n:=h) (by decide : 0<3))) (banda_baja b).1)
  have m:=Nat.lt_of_le_of_lt (base c l z0).2.2
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
       (banda_baja b).2 (Nat.pow_pos (by decide))) (by decide))
  rw [y0,Nat.pow_add 3 h p,Nat.mul_left_comm (3*y+1),
      Nat.mul_left_comm (2^d),Nat.mul_left_comm 3 (3^h)] at m
  exact ⟨p,y0,a,l0,Nat.lt_of_mul_lt_mul_left m⟩

#print axioms potencia
#print axioms limite
#print axioms cancelar

/-- La separación entre precios enteros absorbe el pequeño error
    en el representante elegido. -/
theorem separar {A B C x : Nat} (g : B<A) (h : B*C≤x) :
    B*(x+C)≤A*x := by
  rw [Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add_left h _)
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right x g

theorem techo_origen (j x : Nat) :
    2^j*(iterar j x+1) ≤ 3^peso j x*(x+2^j) := by
  have a:=Nat.div_add_mod x (2^j)
  have b:=Nat.mod_lt x (Nat.pow_pos (n:=j) (by decide : 0<2))
  have e:=FranjaPalabras.estricta j x (x/2^j+1)
    (by rw [Nat.mul_add,Nat.mul_one]; omega)
  have d:=Nat.mul_le_mul_left (2^j) (Nat.succ_le_of_lt e)
  rw [Nat.mul_left_comm,Nat.mul_add (2^j),Nat.mul_one] at d
  exact Nat.le_trans d (Nat.mul_le_mul_left _ (by omega))

theorem menor {j w p d x y Z : Nat}
    (h : 2^j*(Z+1)≤3^w*(x+2^j)) (t : precio j w d p x y)
    (c : 2^j*3^p*2^j≤x)
    (r : 3^p*y<2^d*(Z+1)) : y<x := by
  rcases Nat.eq_or_lt_of_le t.1 with a|a
  · exact t.2 a
  have l:=separar a (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt a)) c)
  have f:=Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left r
    (Nat.pow_pos (n:=j) (by decide : 0<2)))
    (show 2^j*(2^d*(Z+1))≤2^d*3^w*(x+2^j) from by
      rw [Nat.mul_left_comm,Nat.mul_assoc (2^d)]
      exact Nat.mul_le_mul_left _ h)
  rw [←Nat.mul_assoc] at f
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le f l)

theorem precio_recuperado {j w p d x y Z : Nat}
    (h : 3^w*x≤2^j*Z) (b : y<x) (g : 2^j*3^p*d≤x)
    (u : 3*(2^d*Z)≤3^p*(3*y+d)) : precio j w d p x y := by
  refine ⟨Nat.le_of_not_gt ?_,fun _=>b⟩
  intro l
  have a:=separar l g
  have t : 2^d*3^w*x < 2^j*3^p*(x+d) := by
    rw [Nat.mul_assoc,Nat.mul_assoc (2^j)]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_left_comm (2^d)]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
    apply Nat.lt_of_mul_lt_mul_left (a:=3)
    rw [Nat.mul_left_comm 3 (3^p)]
    exact Nat.lt_of_le_of_lt u (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide)))
  exact Nat.not_le_of_gt t a

structure Preparado (j w u x Z : Nat) : Prop where
  alto : 2^j<3^w
  grande : 2^j*3^(w+u)*(2^j+2*(w+u)) < x
  bajo : 3^w*x≤2^j*Z
  techo : 2^j*(Z+1)≤3^w*(x+2^j)

theorem obtener {j w u x Z h V : Nat} (a : Preparado j w u x Z)
    (b : banda h Z V) (t : pase j (w+h) u x V) :
    ∃ y d p, 0<y ∧ y<x ∧ y%2=1 ∧ 2*x≤3*y+1 ∧
      iterar d y=V ∧ peso d y=h+p ∧ p≤w+u ∧ d<2*p ∧
      3*(2^d*Z)≤3^p*(3*y+d) ∧ (3*y+1)*3^p<3*(2^d*(Z+1)) ∧
      precio j w d p x y ∧ (∀ i≤d, 0<i → x≤iterar i y) := by
  obtain ⟨l,y,e,r,g⟩:=t
  have h0:=a.alto
  have z0 : x≤Z := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt a.alto)) a.bajo) (Nat.pow_pos (by decide))
  have m0:=a.grande
  have v : x≤V := Nat.le_trans z0 (Nat.le_trans (Nat.le_mul_of_pos_left Z
    (Nat.pow_pos (n:=h) (by decide : 0<3))) (banda_baja b).1)
  have b0 : ∀ p≤w+u, ∀ t≤2^j+2*(w+u), 2^j*3^p*t≤x :=
    fun p hp t ht=>Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hp)) ht) (Nat.le_of_lt m0)
  have y0 : 0<y := by
    apply Nat.pos_of_ne_zero
    intro k
    rw [k,BandasLibres.cero] at e
    omega
  obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le (Diadica.impares h0 g)
  rw [hq] at g r
  have small : y<x := by
    apply menor a.techo (p:=q) (d:=l) _ (b0 q (by omega) _ (by omega))
    · have f:=Nat.lt_of_le_of_lt (GiroMinimo.piso l y)
        (Nat.mul_lt_mul_of_pos_left (show iterar l y<3^h*(Z+1) by rw [e]; exact (banda_baja b).2)
          (Nat.pow_pos (by decide)))
      rw [hq,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (2^l)] at f
      exact Nat.lt_of_mul_lt_mul_left f
    rw [Nat.add_comm h q] at g
    exact (precio_mas (m:=0) (b:=h)).mp g
  obtain ⟨d,hd,y',c,k⟩:=elegir (p:=h+q) ⟨y0,small,e,by omega⟩
  have t0 : llega x V (peso d y') d y' := ⟨c.1,c.2.1,c.2.2.1,Nat.le_refl _⟩
  have b1 : breve x V (peso d y') d :=
    fun i hi z v0=>k i hi z ⟨v0.1,v0.2.1,v0.2.2.1,Nat.le_trans v0.2.2.2 c.2.2.2⟩
  obtain ⟨p,e1,h1,z1,z2⟩:=cancelar b t0 b1 z0
  have s0:=base c k v
  have s1:=c.2.2.2
  have p0 : p≤w+u := by omega
  have d0 : d≤2^j+2*(w+u) := Nat.le_trans (by omega : d≤2*(w+u)) (Nat.le_add_left _ _)
  exact ⟨y',d,p,c.1,c.2.1,s0.1,s0.2.1,c.2.2.1,e1,p0,h1,z1,z2,
    precio_recuperado a.bajo c.2.1 (b0 p p0 d d0) z1,altura c k⟩

#print axioms techo_origen
#print axioms menor
#print axioms precio_recuperado
#print axioms obtener

theorem indice {j w u x Z h V : Nat} (a : Preparado j w u x Z)
    (b : banda h Z V) (t : pase j (w+h) u x V) : h<w+u := by
  obtain ⟨y,d,p,_,_,_,_,_,e,r,l,_⟩:=obtener a b t
  have :=UltimoImpar.tope d y
  omega

def incremento (j w u : Nat) := (2^j+2*(w+u)+2)*3^w

theorem preparar {j w x : Nat} (u : Nat) (x0 : 0<x) (v : peso j x=w)
    (a : 2^j<3^w) :
    let y:=x+2^j*(3^u*incremento j w u)
    Preparado j w u y (iterar j y) := by
  intro y
  have p : peso j y=w := (alzar j x _).2.trans v
  have b:=GiroMinimo.piso j y
  have c:=techo_origen j y
  rw [p] at b c
  refine ⟨a,?_,b,c⟩
  unfold y incremento
  rw [Nat.pow_add]
  have eq : 2^j*(3^u*((2^j+2*(w+u)+2)*3^w))=
      2^j*(3^w*3^u)*(2^j+2*(w+u)+2) := by ac_rfl
  rw [eq]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2))
    (Nat.lt_add_of_pos_left x0)

#print axioms indice
#print axioms preparar
end VentanaBandas
