/- El nivel inferior lee a impares y luego PI. El superior lee
   los mismos impares y luego PP. Ambos se fijan con un solo índice. -/
import PrimeraExtrema
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
attribute [local irreducible] iterar peso T

theorem dosSitios {x y w p a z : Nat} (e : empareja x y w p)
    (d : min x y+1=2^a*z) (r : 3^a*z%4=3) :
    2^a∣x+1 ∧ 2^a∣y+1 ∧ empareja (iterar a x) (iterar a y) (w+a) (p+a) ∧
    min (iterar a x) (iterar a y)%4=2 := by
  have t (v : Nat) (l : 2^a∣v+1) (u : v%3=2) : iterar a v%3=2 := by
    cases a with
    | zero => rwa [iterar]
    | succ i =>
      obtain ⟨k,h⟩ := l
      have g := unos h
      rw [Nat.pow_succ',Nat.mul_assoc] at g
      omega
  have f (v : Nat) (q : v+1=2^a*z) :
      2^a∣v+1 ∧ 2^a∣3*v+2+1 ∧ iterar a (3*v+2)=3*iterar a v+2 ∧
      iterar a v%4=2 := by
    have g : 3*v+2+1=2^a*(3*z) := by rw [Nat.mul_left_comm,←q]; omega
    have i := unos g
    rw [Nat.mul_left_comm] at i
    have j := unos q
    exact ⟨⟨_,q⟩,⟨_,g⟩,by omega,by omega⟩
  obtain ⟨u,v,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · obtain ⟨h,i,j,k⟩ := f x (by omega)
    exact ⟨h,i,⟨t x h u,t _ i v,Or.inl ⟨j,by omega⟩⟩,by omega⟩
  · obtain ⟨h,i,j,k⟩ := f y (by omega)
    exact ⟨i,h,⟨t _ i u,t y h v,Or.inr ⟨j,by omega⟩⟩,by omega⟩

theorem traslada {x y w p : Nat} (e : empareja x y w p) (l : 0<w) (g : 0<p) (t : Nat) :
    empareja (x+3^w*t) (y+3^p*t) w p ∧
    min (x+3^w*t) (y+3^p*t)=min x y+3^min w p*t := by
  have d (j : Nat) (h : 0<j) : 3∣3^j*t :=
    Nat.dvd_mul_right_of_dvd (by simpa using Nat.pow_dvd_pow 3 (show 1≤j by omega)) _
  have a := d w l
  have b := d p g
  obtain ⟨u,v,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.min_eq_left (by omega : w≤w+1)]
    exact ⟨⟨by omega,by rw [Nat.add_mod,Nat.mul_mod]; omega,Or.inl ⟨by omega,rfl⟩⟩,by omega⟩
  · rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.min_eq_right (by omega : p≤p+1)]
    exact ⟨⟨by rw [Nat.add_mod,Nat.mul_mod]; omega,by omega,Or.inr ⟨by omega,rfl⟩⟩,by omega⟩

def Salida (f : Fila) (t a : Nat) :=
  ∃ z, min (X f) (Y f)+1+3^min (W f) (P f)*t=2^a*z ∧ 3^a*z%4=3

theorem realiza (f : Fila) (a : Nat) : ∃ t, ∀ i, Salida f (t+2^(a+2)*i) a := by
  let p := min (W f) (P f)
  obtain ⟨t,u,g⟩ := ajustar (min (X f) (Y f)+1) (2^a*(3^a*3)) (3^p) (a+2) (imparTres _)
  have r : 3^a*(3^a*3)%4=3 := by
    clear g
    induction a with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ',show 3*3^i*(3*3^i*3)=9*(3^i*(3^i*3)) by
        rw [show 9=3*3 by decide]; ac_rfl]
      omega
  refine ⟨t,fun i => ⟨3^a*3+4*(u+3^p*i),?_,?_⟩⟩
  · rw [Nat.mul_add (3^min (W f) (P f)),←Nat.add_assoc,g,Nat.pow_add 2 a 2,
        show 2^2=4 by decide,Nat.mul_add (2^a),Nat.mul_add 4,Nat.mul_add (2^a) (4*u)]
    unfold p
    ac_rfl
  · rw [Nat.mul_add (3^a),Nat.mul_left_comm (3^a) 4]
    omega

#print axioms dosSitios
#print axioms traslada
#print axioms realiza
end RamaImpar.Extremos
