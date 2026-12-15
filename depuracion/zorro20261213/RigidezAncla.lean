/- Con nueve pares disponibles, una última entrada par es incompatible
   con seis impares y el destino −1 módulo 729. -/
import RigidezVecino
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3500000
attribute [local irreducible] iterar peso T

def imposible : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | k+1, p, e, y =>
    p != 0 && (e==0 || imposible k p (e-1) (2*y)) &&
    (y%3 != 2 || imposible k (p-1) e ((2*y-1)/3))

theorem leeImposible {k p e y m j t : Nat}
    (b : imposible k p e y=true) (a : iterar j m=y+3^p*t)
    (u : p≤peso j m) (v : j≤peso j m+e) : False := by
  induction k generalizing p e y j t with
  | zero => simp [imposible] at b
  | succ k ih =>
    rw [imposible] at b
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at b
    obtain ⟨⟨pos,par⟩,impar⟩ := b
    cases j with
    | zero => rw [peso] at u; omega
    | succ j =>
      rw [(ultimo j m).1] at a
      rw [(ultimo j m).2] at u v
      rcases marcha (iterar j m) with ⟨l,r⟩|⟨l,r⟩
      · rcases par with h|h
        · have := cantidad j m; omega
        refine ih (j:=j) (t:=2*t) h ?_ (by omega) (by omega)
        rw [r,a,Nat.mul_add]
        ac_rfl
      · obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero pos
        subst p
        rw [Nat.pow_succ',Nat.mul_assoc] at a
        rcases impar with h|h
        · omega
        rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at h
        refine ih (j:=j) (t:=2*t) h ?_ (by omega) (by omega)
        rw [show 3^q*(2*t)=2*(3^q*t) by ac_rfl]
        omega

theorem nueve : imposible 15 6 8 1456=true := by decide +kernel

theorem ultimoNueve {j m : Nat} (d : 729 ∣ iterar j m+1)
    (u : 6≤peso j m) (v : j≤peso j m+9) :
    ∃ i, j=i+1 ∧ peso j m=peso i m+1 ∧ 3*iterar i m+1=2*iterar j m := by
  cases j with
  | zero => rw [peso] at u; omega
  | succ j =>
    rw [(ultimo j m).1] at d ⊢
    rw [(ultimo j m).2] at u v ⊢
    rcases marcha (iterar j m) with ⟨l,r⟩|⟨l,r⟩
    · obtain ⟨t,h⟩ := d
      exact (leeImposible (m:=m) (j:=j) (t:=2*(t-1)) nueve (by omega)
        (by omega) (by omega)).elim
    · exact ⟨j,rfl,by omega,r⟩

theorem seisImpares {p a j m : Nat} (hp : 22≤p) (w : peso j m≤p+(a+1))
    (c : 2^j*3^(p+(a+1)-peso j m)≤9*2^(28+(a+1))) :
    6≤peso j m ∧ j≤peso j m+9 := by
  have r := cantidad j m
  constructor
  · apply Classical.byContradiction
    intro no
    have u := cambiar (a:=5) (b:=18+a) (c:=peso j m) (d:=23+a-peso j m)
      (by omega) (by omega)
    have h := Nat.le_trans u (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) r)
      (Nat.pow_le_pow_right (n:=3) (by decide)
        (show 23+a-peso j m≤p+(a+1)-peso j m by omega)))
    have g := Nat.le_trans h c
    rw [Nat.pow_add 3 18 a,show 28+(a+1)=29+a by omega,Nat.pow_add 2 29 a,
        ←Nat.mul_assoc,←Nat.mul_assoc] at g
    have := Nat.pow_le_pow_left (by decide : 2≤3) a
    have := Nat.two_pow_pos a
    omega
  · have u := Nat.pow_le_pow_left (by decide : 2≤3) (p+(a+1)-peso j m)
    have b := Nat.le_trans (Nat.mul_le_mul_left _ u) c
    rw [←Nat.pow_add] at b
    apply Classical.byContradiction
    intro no
    have k := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 28+(a+1)+4 ≤ j+(p+(a+1)-peso j m) by omega)
    rw [Nat.pow_add 2 (28+(a+1)) 4] at k
    have := Nat.two_pow_pos (28+(a+1))
    omega

theorem ancla {p a b m j : Nat} (hp : 22≤p) (hb : 243 ∣ b) (pos : 0<b)
    (al : Alcanza (28+a) (p+a) (3^a*b-1) m j) :
    ∃ i, j=i+a ∧ Alcanza 28 p (2^a*b-1) m i := by
  induction a generalizing b j with
  | zero => exact ⟨j,rfl,by simpa using al⟩
  | succ a ih =>
    obtain ⟨l,w,c⟩ := al
    have t := seisImpares hp w c
    have u : 729 ∣ iterar j m+1 := by
      rw [l,Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) pos)]
      obtain ⟨d,hd⟩ := hb
      rw [hd,Nat.pow_succ']
      exact ⟨3^a*d,by rw [show (729:Nat)=3*243 by decide]; ac_rfl⟩
    obtain ⟨k,rfl,f,g⟩ := ultimoNueve u t.1 t.2
    rw [Nat.pow_succ',Nat.mul_assoc] at l
    have y := Nat.mul_pos (Nat.pow_pos (n:=a) (by decide : 0<3)) pos
    have x : iterar k m=3^a*(2*b)-1 := by
      rw [show 3^a*(2*b)=2*(3^a*b) by ac_rfl]
      omega
    rw [f,←Nat.add_assoc p a 1,Nat.add_sub_add_right,Nat.pow_succ',
        Nat.mul_assoc,←Nat.add_assoc 28 a 1,Nat.pow_succ 2 (28+a)] at c
    obtain ⟨i,hi,r⟩ := ih (Nat.dvd_mul_left_of_dvd hb _) (by omega : 0<2*b)
      (show Alcanza (28+a) (p+a) (3^a*(2*b)-1) m k from ⟨x,by omega,by omega⟩)
    rw [Nat.pow_succ 2 a,Nat.mul_assoc (2^a)]
    exact ⟨i,by omega,r⟩

#print axioms leeImposible
#print axioms nueve
#print axioms ultimoNueve
#print axioms seisImpares
#print axioms ancla
end RamaImpar
