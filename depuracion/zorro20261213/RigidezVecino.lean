/- Todo visitante bajo el presupuesto afín tiene que pasar por un vecino
   exacto cuando la racha s es larga frente a la cantidad de pares posteriores. -/
import RigidezCoste
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

theorem sumaPesos (j h m : Nat) : peso (j+h) m = peso j m+peso h (iterar j m) := by
  induction h with
  | zero => simp [peso]
  | succ h ih =>
    rw [←Nat.add_assoc j h 1,(ultimo (j+h) m).2,(ultimo h (iterar j m)).2,
        ih, Salidas.sumar,Nat.add_assoc]

theorem relojMinimo {j h m s p u : Nat} (hp : 13≤p) (hs : 4*(h-u)+17≤s)
    (c : 2^j*3^(p+s+u-peso j m) ≤ 9*2^(16+s+h)) : h≤j := by
  apply Classical.byContradiction
  intro no
  have w := cantidad j m
  have l := cambiar (a:=h) (b:=p+s) (c:=j) (d:=p+s+h-j) (by omega) (by omega)
  have b := Nat.pow_le_pow_right (n:=3) (by decide)
    (show p+s+h-j≤p+s+u-peso j m+(h-u) by omega)
  have k := Nat.le_trans l (Nat.mul_le_mul_left _ b)
  rw [Nat.pow_add 3 _ (h-u), ← Nat.mul_assoc _ _ (3^(h-u))] at k
  have g := Nat.le_trans k (Nat.mul_le_mul_right (3^(h-u)) c)
  rw [Nat.pow_add 2 _ h,Nat.mul_comm (2^(16+s)), ←Nat.mul_assoc 9,Nat.mul_comm 9,
      Nat.mul_assoc (2^h),Nat.mul_assoc (2^h)] at g
  have q := Nat.le_of_mul_le_mul_left g (Nat.two_pow_pos h)
  have a := escala (n:=s) (h:=h-u) (by omega)
  have d := Nat.mul_lt_mul_of_pos_left a (show 0<3^13 by decide)
  have y := Nat.pow_le_pow_right (n:=3) (by decide) (show 13+s≤p+s by omega)
  rw [Nat.pow_add 3 13 s] at y
  rw [Nat.pow_add 2 16 s] at q
  have t := Nat.lt_of_lt_of_le d (Nat.le_trans y q)
  simp only [←Nat.mul_assoc] at t
  rw [Nat.mul_assoc _ (2^s),Nat.mul_assoc _ (2^s)] at t
  omega

theorem objetivo {m j p s h u v q y : Nat}
    (hp : 13≤p) (hs : 4*(h-u)+17≤s)
    (c : 3^(s+u)*q≤2^h*(y+1) ∧ 2^h*(y+1)≤3^(s+u)*q+3^h)
    (vv : peso h (iterar j m)=v)
    (al : Alcanza (16+s+h) (p+s+u) y m (j+h)) :
    let L := s+u-v
    iterar j m+1=3^L*q ∧ Alcanza (16+s) (p+L) (3^L*q-1) m j := by
  let L := s+u-v
  let w := peso j m
  let e := j-w
  let z := 3^L*q
  have a := cantidad h (iterar j m)
  have b := cantidad j m
  have v1 : v≤h := by omega
  have lv : L+v=s+u := by unfold L; omega
  obtain ⟨igual,pesos,coste⟩ := al
  rw [Salidas.sumar] at igual
  rw [sumaPesos,vv] at pesos coste
  have w1 : w≤p+L := by unfold w; omega
  have recorte : 2^j*3^(p+L-w) ≤ 9*2^(16+s) := by
    rw [show p+s+u-(peso j m+v)=p+L-w by unfold w; omega,
        Nat.pow_add 2 j h,Nat.mul_comm (2^j), Nat.mul_assoc,
        Nat.pow_add 2 (16+s) h,Nat.mul_comm (2^(16+s)),←Nat.mul_assoc 9,
        Nat.mul_comm 9,Nat.mul_assoc (2^h) 9] at coste
    exact Nat.le_of_mul_le_mul_left coste (Nat.two_pow_pos h)
  have he : e≤h-u+6 := by
    have g := Nat.pow_le_pow_left (by decide : 2≤3) (p+L-w)
    have t := Nat.le_trans (Nat.mul_le_mul_left _ g) recorte
    rw [←Nat.pow_add] at t
    apply Classical.byContradiction
    intro no
    have k := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 16+s+4≤j+(p+L-w) by unfold e at no; omega)
    rw [Nat.pow_add 2 (16+s) 4,show 2^4=16 by decide] at k
    have := Nat.two_pow_pos (16+s)
    omega
  have vale : iterar j m+1=z := by
    apply Classical.byContradiction
    intro d
    let r := min w L
    have a1 := lejos (c:=r) (show r≤peso j m from Nat.min_le_left _ _)
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (Nat.min_le_right w L)) q) d
    have a2 : 3^v*dist (iterar j m+1) z ≤ 3^h := by
      have t := errorAumentado h (iterar j m)
      rw [igual,vv] at t
      rw [←escalaDist,show 3^v*z=3^(s+u)*q by
        unfold z; rw [←Nat.mul_assoc,←Nat.pow_add,show v+L=s+u by omega]]
      unfold dist
      omega
    exact incompatible hp hs lv (show j=e+w by unfold e w; omega) w1
      (Nat.min_le_right w L) (by omega) he a1 a2 recorte
  exact ⟨vale,by change iterar j m=z-1; omega,w1,recorte⟩

theorem obligado {m j p s h u v q x : Nat}
    (hp : 13≤p) (hs : 4*(h-u)+17≤s) (cx : x+1=3^s*q)
    (ux : peso h x=u) (vv : peso h (iterar j m)=v)
    (al : Alcanza (16+s+h) (p+s+u) (iterar h x) m (j+h)) :
    let L := s+u-v
    iterar j m+1=3^L*q ∧ Alcanza (16+s) (p+L) (3^L*q-1) m j := by
  have a := errorAumentado h x
  rw [ux,cx,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm u s] at a
  exact objetivo hp hs a vv al

theorem rigidez {m J p s h q x : Nat}
    (hp : 13≤p) (hs : 4*(h-peso h x)+17≤s) (cx : x+1=3^s*q)
    (al : Alcanza (16+s+h) (p+s+peso h x) (iterar h x) m J) :
    ∃ j, J=j+h ∧
      let L := s+peso h x-peso h (iterar j m)
      iterar j m+1=3^L*q ∧ Alcanza (16+s) (p+L) (3^L*q-1) m j := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (relojMinimo hp hs al.2.2)
  rw [Nat.add_comm] at hj
  subst J
  exact ⟨j,rfl,obligado hp hs cx rfl rfl al⟩

#print axioms sumaPesos
#print axioms relojMinimo
#print axioms objetivo
#print axioms obligado
#print axioms rigidez
end RamaImpar
