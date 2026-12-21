import PlazoSigno
import BandaSemilla

/- Separar el precio y el orden aun al leer tritos externos.
   Trasladar el módulo ternario de una cabecera a otra. -/
namespace CasasTritos
open Salidas Reinicios PrecioLibre BandaSemilla UnSigno

theorem reserva {d p : Nat} (a : p≤16) (h : 2^d<3^p) :
    1000*2^d≤999*3^p := by
  have k : d<26 := Nat.lt_of_not_ge fun g=>Nat.not_lt_of_ge
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) a)
      (Nat.le_trans (by decide : (3:Nat)^16≤2^26) (Nat.pow_le_pow_right (by decide) g))) h
  have q : ∀ i<17, ∀ n<26, (2:Nat)^n<3^i → 1000*2^n≤999*3^i := by decide +kernel
  exact q p (by omega) d k h

theorem separa {j v d p : Nat} (m : j≤688) (l : p≤v+16)
    (h : 2^d*3^v<2^j*3^p) : 1000*(2^d*3^v)≤999*(2^j*3^p) := by
  by_cases g : p≤v
  · exact PlazoSigno.separa g m h
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (by omega : v≤p)
  by_cases b : d<j
  · have a : 2*2^d≤2^j := by rw [←Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) b
    have t:=Nat.mul_le_mul a (Nat.pow_le_pow_right (by decide : 0<3) (by omega : v≤v+k))
    rw [Nat.mul_assoc] at t
    omega
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : j≤d)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm (2^j) (2^t),←Nat.mul_assoc (2^j) (3^v)] at h ⊢
  rw [Nat.mul_left_comm 1000,Nat.mul_left_comm 999]
  exact Nat.mul_le_mul_left _ (reserva (by omega) (Nat.lt_of_mul_lt_mul_left h))

theorem ordena {j x v z d y : Nat} (m : j≤688) (t : 999*(j+2)<3*x)
    (a : destino j x v z) (b : iterar d y=z) (l : peso d y≤v+16)
    (c : precio j v d (peso d y) x y) : y<x := by
  rcases Nat.eq_or_lt_of_le c.1 with e|e
  · exact c.2 e
  have h : (2^j*3^peso d y)*(3*y)≤(2^d*3^v)*(3*x+peso j x+2) := by
    have r:=Nat.mul_le_mul_left (2^j*3) (GiroMinimo.piso d y)
    rw [b] at r
    calc
      _ = 2^j*3*(3^peso d y*y) := by ac_rfl
      _ ≤ _ := r
      _ = 2^d*(3*(2^j*z)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ a.2
      _ = _ := by ac_rfl
  have r:=Nat.le_trans (Nat.mul_le_mul_left 1000 h)
    (show 1000*((2^d*3^v)*(3*x+peso j x+2))≤999*(2^j*3^peso d y)*(3*x+peso j x+2) by
      rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (separa m l e))
  rw [Nat.mul_left_comm 1000,Nat.mul_assoc 999,Nat.mul_left_comm 999] at r
  have := Nat.le_of_mul_le_mul_left r (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have := UltimoImpar.tope j x
  omega

theorem testigo {j x v z u : Nat} (m : j≤688) (t : 999*(j+2)<3*x)
    (a : destino j x v z) (l : u≤16) (g : pase j v u x z) : visita x z := by
  obtain ⟨d,y,b,h,c⟩:=g
  refine ⟨y,?_,ordena m t a b (by omega) c,d,b⟩
  apply Nat.lt_of_not_ge
  intro h0
  have r : ∀ i, iterar i 0=0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  rw [show y=0 by omega, r] at b
  have p:=a.1
  rw [←b,Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at p
  have := Nat.le_of_mul_le_mul_left p (Nat.pow_pos (by decide))
  omega


def gira (m k t : Nat) := (t+k)%m

theorem deshacer {m t : Nat} (k : Nat) (h : t<m) :
    gira m (m-k%m) (gira m k t)=t := by
  have a:=Nat.mod_lt k (show 0<m by omega)
  unfold gira
  rw [←Nat.add_mod_mod t k m, Nat.mod_add_mod,
      Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt a),Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem girar {m t : Nat} (k : Nat) (h : t<m) :
    gira m k (gira m (m-k%m) t)=t := by
  have a:=Nat.mod_lt k (show 0<m by omega)
  unfold gira
  rw [Nat.mod_add_mod,←Nat.add_mod_mod _ k m,Nat.add_assoc,Nat.sub_add_cancel
    (Nat.le_of_lt a),Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem tritos (r h t b : Nat) (a : b≤14) :
    (r+589824*gira (3^b) (2414182*h) t)%3^(2+b)=
    (r+9*h+589824*t)%3^(2+b) := by
  let u:=t+2414182*h
  have e : r+589824*u=r+9*h+589824*t+3^16*(33079*h) := by
    unfold u
    omega
  have c : r+589824*(u%3^b)+3^(2+b)*(65536*(u/3^b))=r+589824*u := by
    have g : 3^(2+b)*(65536*(u/3^b))=589824*(3^b*(u/3^b)) := by
      rw [Nat.pow_add, show 589824=3^2*65536 by decide]
      ac_rfl
    rw [g,Nat.add_assoc,←Nat.mul_add,Nat.mod_add_div]
  change (r+589824*(u%3^b))%3^(2+b)=_
  rw [←Nat.add_mul_mod_self_left _ _ (65536*(u/3^b)),c,e]
  obtain ⟨k,hk⟩:=Nat.pow_dvd_pow 3 (by omega : 2+b≤16)
  rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem coordina (r h t b p : Nat) (a : b≤14) (d : p≤2+b) :
    (r+589824*gira (3^b) (2414182*h) t)%3^p=(r+9*h+589824*t)%3^p := by
  have m:=Nat.pow_dvd_pow 3 d
  rw [←Nat.mod_mod_of_dvd _ m,tritos _ _ _ _ a,Nat.mod_mod_of_dvd _ m]

#print axioms separa
#print axioms ordena
#print axioms testigo
#print axioms deshacer
#print axioms girar
#print axioms coordina
end CasasTritos
