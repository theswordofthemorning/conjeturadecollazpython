import IntervaloVisita

/- Coste de la ruta antes de consumir el último trito interno.
   Se evitan logaritmos y divisiones en la cota de la traslación. -/
namespace BandaSemilla
open Salidas Reinicios

def limite (j x a b : Nat) := ∀ i≤j, a*2^i ≤ b*3^peso i x

theorem parcial {j x a b : Nat} (h : limite j x a b) :
    a*(3*(2^j*iterar j x)) ≤ 3^peso j x*(a*(3*x)+b*peso j x) := by
  induction j generalizing x a b with
  | zero => simp [iterar,peso]
  | succ j ih =>
    have p : a≤b := by simpa [peso] using h 0 (by omega)
    have q : limite j (T x) (a*2) (b*3^(x%2)) := by
      intro i hi
      have g:=h (i+1) (by omega)
      rw [peso,Nat.pow_succ',Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at g
      exact g
    have g:=ih q
    rw [Nat.pow_succ',iterar,peso,Nat.pow_add,Nat.mul_comm (3^(x%2)),
        Nat.mul_assoc (3^peso j (T x))]
    refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans g ?_)
    apply Nat.mul_le_mul_left
    have z : 2*T x=3^(x%2)*x+x%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with b|b <;> simp [T,b] <;> omega
    have t : a*(3*(x%2)) ≤ 3^(x%2)*(b*(x%2)) := by
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;> simp <;> omega
    rw [show a*2*(3*T x)=a*(3*(2*T x)) by ac_rfl,z]
    rw [Nat.mul_add 3,Nat.mul_add a]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left t _) _) ?_
    rw [Nat.mul_add b,Nat.mul_add (3^_) (a*(3*x)),Nat.mul_add (3^_)]
    exact Nat.le_of_eq (by ac_rfl)

def alto (j x : Nat) := ∀ i≤j, 2^i ≤ 3^peso i x

theorem alta {j x : Nat} (h : alto j x) :
    3*(2^j*iterar j x) ≤ 3^peso j x*(3*x+peso j x) := by
  have a : limite j x 1 1 := by
    intro i e
    simpa only [Nat.one_mul] using h i e
  simpa only [Nat.one_mul] using parcial a

theorem desde_final {j v l y : Nat}
    (h : ∀ i≤l, 2^j ≤ 2^(l-i)*3^(v-peso (l-i) (iterar i y)))
    (p : peso l y=v) (e : Nat) (d : l=j+e) : limite l y 1 (2^e) := by
  intro i hi
  have a:=IntervaloVisita.suma i (l-i) y
  rw [Nat.add_sub_of_le hi,p] at a
  have q:=h i hi
  rw [show v-peso (l-i) (iterar i y)=peso i y by omega] at q
  rw [Nat.one_mul]
  have s:=Nat.mul_le_mul_left (2^e) q
  rw [←Nat.pow_add,Nat.add_comm e j,←d,Nat.mul_left_comm] at s
  have u : 2^l=2^(l-i)*2^i := by rw [←Nat.pow_add,Nat.sub_add_cancel hi]
  rw [u] at s
  exact Nat.le_of_mul_le_mul_left s (Nat.pow_pos (by decide))


def destino (j x v z : Nat) :=
    3^v*(3*x) ≤ 3*(2^j*z)+3^v*6 ∧
    3*(2^j*z) ≤ 3^v*(3*x+peso j x+2)

theorem principal {j x : Nat} (h : alto j x) :
    destino j x (peso j x) (iterar j x) := by
  have p:=Nat.mul_le_mul_left 3 (GiroMinimo.piso j x)
  rw [Nat.mul_left_comm] at p
  constructor
  · exact Nat.le_trans p (Nat.le_add_right _ _)
  exact Nat.le_trans (alta h) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem izquierda {j x v z a : Nat} (h : alto j x) (u : peso j x=v+1)
    (r : iterar j x=3*z+a) (b : a≤2) : destino j x v z := by
  have p:=GiroMinimo.piso j x
  have q:=alta h
  have g:=h j (Nat.le_refl _)
  rw [r,u,Nat.pow_succ,Nat.mul_add,Nat.mul_left_comm (2^j) 3] at p
  rw [r,u,Nat.pow_succ,Nat.mul_add,Nat.mul_left_comm (2^j) 3] at q
  rw [u,Nat.pow_succ] at g
  have d:=Nat.mul_le_mul g b
  constructor
  · rw [Nat.mul_assoc] at p
    omega
  have v' : 3*(3*(2^j*z))≤3*(3^v*(3*x+(v+1))) := by
    rw [Nat.mul_assoc (3^v),Nat.mul_left_comm (3^v) 3] at q
    omega
  rw [u]
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left v' (by decide))
    (Nat.mul_le_mul_left _ (by omega))

theorem derecha {j x a : Nat} (h : alto j x) (b : a≤2) :
    destino j x (peso j x+1) (3*iterar j x+a) := by
  have p:=Nat.mul_le_mul_left 3 (GiroMinimo.piso j x)
  have q:=alta h
  have d:=Nat.mul_le_mul (h j (Nat.le_refl _)) b
  unfold destino
  rw [Nat.mul_add (2^j),Nat.mul_left_comm (2^j) 3,Nat.pow_succ,
    Nat.mul_assoc (3^_),Nat.mul_left_comm (3^_) 3,Nat.mul_assoc (3^_),
    Nat.mul_left_comm (3^_) 3,Nat.mul_add (3^_) _ 2]
  rw [Nat.mul_assoc (3^peso j x) 3 (3*x+peso j x+2),Nat.mul_left_comm (3^peso j x) 3 (3*x+peso j x+2), Nat.mul_add (3^peso j x) (3*x+peso j x) 2]
  omega

theorem banda {j x v z e y : Nat} (h : destino j x v z)
    (p : peso (j+e) y=v) (r : iterar (j+e) y=z)
    (g : ∀ i≤j+e, 2^j ≤ 2^(j+e-i)*3^(v-peso (j+e-i) (iterar i y))) :
    3*y ≤ 2^e*(3*x+peso j x+2) ∧ 2^e*(3*x) ≤ 3*y+2^e*(v+6) := by
  have b:=parcial (desde_final g p e rfl)
  rw [p,r,Nat.pow_add,Nat.one_mul,Nat.one_mul] at b
  have a:=Nat.mul_le_mul_left 3 (GiroMinimo.piso (j+e) y)
  rw [p,r,Nat.pow_add,Nat.mul_left_comm] at a
  have i:=Nat.mul_le_mul_left (2^e) h.1
  have u:=Nat.mul_le_mul_left (2^e) h.2
  have w : 2^e*(3*(2^j*z))=3*(2^j*2^e*z) := by ac_rfl
  rw [Nat.mul_left_comm, Nat.mul_add (2^e), w,Nat.mul_left_comm (2^e) (3^v) 6] at i
  rw [w,Nat.mul_left_comm (2^e) (3^v)] at u
  constructor
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans a u) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=v) (by decide : 0<3))
  rw [Nat.mul_add (2^e), ←Nat.add_assoc,Nat.mul_add (3^v) (3*y+_)]
  exact Nat.le_trans i (Nat.add_le_add_right b _)

theorem nueve {p d e : Nat} (hp : p≤16) (hd : p≤d)
    (h : 2^(e+d)<3^p) : e≤9 := by
  have q : 3^p ≤ 2^(10+p) := by
    have a : ∀ i<17, (3:Nat)^i ≤ 2^(10+i) := by decide +kernel
    exact a p (by omega)
  apply Nat.le_of_not_gt
  intro g
  exact Nat.not_lt_of_ge (Nat.le_trans q
    (Nat.pow_le_pow_right (by decide) (by omega))) h

theorem mover {j e x y z v : Nat} (r : iterar (j+e) y=z)
    (p : peso (j+e) y=v) (t : Nat) :
    let b:=y+2^(j+e)*t
    iterar (j+e) b=z+3^v*t ∧ peso (j+e) b=v ∧
      b+2^e*x=y+2^e*(x+2^j*t) := by
  dsimp only
  rw [(alzar _ _ _).1,(alzar _ _ _).2,r,p,Nat.pow_add,
      Nat.mul_add (2^e)]
  exact ⟨rfl,rfl,by ac_rfl⟩

#print axioms parcial
#print axioms principal
#print axioms izquierda
#print axioms derecha
#print axioms banda
#print axioms nueve
#print axioms mover
end BandaSemilla
