/- La unicidad con reloj máximo al lado derecho se transmite a cualquier
   longitud de racha desde una sola comprobación en el corte de estabilidad. -/
import UnicaTardia
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4600000
set_option maxRecDepth 10000
attribute [local irreducible] iterar peso T

def UnicoD (n h : Nat) : Prop :=
  ∀ m j, Alcanza h (peso h n+3) (3*iterar h n+2) m j → 9*m=8*n+7 ∧ j=h+3

theorem exponente {h p m j y : Nat} (v : Alcanza h p y m j) (a : j=h+3) :
    p=peso j m := by
  obtain ⟨_,u,w⟩ := v
  by_cases b : p=peso j m
  · exact b
  have g := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤p-peso j m by omega)
  have d := Nat.le_trans (Nat.mul_le_mul_left (2^j) g) w
  rw [a,Nat.pow_add] at d
  have := Nat.two_pow_pos h
  omega

theorem bajaUnico {n h i : Nat} (e : UnicoD (n+9*2^h*i) h) : UnicoD n h := by
  intro m j v
  have t : Alcanza h (peso h (n+9*2^h*i)+3) (3*iterar h (n+9*2^h*i)+2)
      (m+2^j*3^(peso h n+3-peso j m)*i) j := by
    have d := v.2.1
    unfold Alcanza
    rw [(alzarNueve _ _ _).1,(alzarNueve _ _ _).2,Nat.mul_assoc (2^j),
        (alzar j m _).1,(alzar j m _).2,v.1,←Nat.mul_assoc (3^peso j m),←Nat.pow_add,
        Nat.add_sub_of_le d,show peso h n+3=peso h n+2+1 by omega,Nat.pow_succ' (m:=3) (n:=peso h n+2),
        Nat.mul_assoc 3 (3^(peso h n+2)),Nat.mul_add]
    exact ⟨by omega,v.2⟩
  obtain ⟨eq,g⟩ := e _ _ t
  rw [exponente v g,Nat.sub_self,Nat.pow_zero,Nat.mul_one,g,Nat.pow_add,Nat.mul_assoc (2^h),
      Nat.mul_left_comm (2^h) (2^3) i,Nat.mul_assoc 9 (2^h)] at eq
  exact ⟨by omega,g⟩

theorem quitaUnico {n h : Nat} (o : iterar h n%2=1) (e : UnicoD n (h+1)) : UnicoD n h := by
  intro m j v
  have d : (3*iterar h n+2)%2=1 := by omega
  have y : T (3*iterar h n+2)=3*T (iterar h n)+2 := by
    unfold T
    rw [if_neg (by omega),if_neg (by omega)]
    omega
  have t : Alcanza (h+1) (peso (h+1) n+3) (3*iterar (h+1) n+2) m (j+1) := by
    unfold Alcanza
    rw [(ultimo j m).1,(ultimo j m).2,(ultimo h n).1,(ultimo h n).2,o,v.1,d,y,
        show peso h n+1+3=peso h n+3+1 by omega,Nat.add_sub_add_right,Nat.pow_succ' (m:=2) (n:=j),
        Nat.mul_assoc,Nat.pow_succ 2 h]
    have := v.2
    exact ⟨rfl,by omega,by omega⟩
  have := e _ _ t
  omega

theorem acortaUnico {n H K a : Nat} (l : a≤K) (r : 2^K∣iterar H n+1)
    (s : UnicoD n (H+K)) : UnicoD n (H+a) := by
  induction l with
  | refl => exact s
  | @step k l ih =>
    have g := (racha _ _).mpr r k (by omega)
    rw [←Salidas.sumar] at g
    change UnicoD n (H+k+1) at s
    exact ih (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k≤k+1)) r) (quitaUnico g s)

theorem expandeUnico {n H a K : Nat} (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r : 2^a∣iterar H n+1) (s : UnicoD n (H+min a K)) : UnicoD n (H+a) := by
  intro m j v
  have eq (l : Nat) (d : 2^l∣iterar H n+1) :
      peso (H+l) n+3=peso H n+3+l ∧
      3*iterar (H+l) n+2=iterar l (3*iterar H n+2) := by
    rw [sumaPesos,Salidas.sumar,pesoUnos d]
    obtain ⟨q,t⟩ := d
    have u := unos t
    have f := unos (by rw [Nat.mul_left_comm]; omega :
        3*iterar H n+2+1=2^l*(3*q))
    rw [Nat.mul_left_comm] at f
    omega
  have x : 2^a∣3*iterar H n+2+1 := by
    rw [show 3*iterar H n+2+1=3*(iterar H n+1) by omega]
    exact Nat.dvd_mul_left_of_dvd r 3
  rw [(eq a r).1,(eq a r).2] at v
  obtain ⟨i,u,t⟩ := retrocesoRacha (by omega : H+2≤peso H n+3+(H-peso H n))
    (by omega) x (escalaRacha b) v
  have d := eq (min a K) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) r)
  rw [←d.1,←d.2] at t
  have := s _ _ t
  omega

theorem unicoRacha {n H K k t a : Nat}
    (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r : 2^K ∣ iterar H (n+9*2^H*k)+1)
    (s : ∀ i, UnicoD (n+9*2^H*k+9*2^(H+K)*i) (H+K))
    (u : 2^a ∣ iterar H (n+9*2^H*t)+1) : UnicoD (n+9*2^H*t) (H+a) := by
  apply expandeUnico (K:=K) (by rwa [(alzarNueve _ _ _).2]) u
  obtain ⟨d,o,g⟩ := indiceDesde n H K (max k t)
  obtain ⟨i,_,e⟩ := mismaRacha (show k≤d by omega) r g
  have sd : UnicoD (n+9*2^H*d) (H+K) := by rw [e]; exact s i
  have vd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right a K)) g
  have vt := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) u
  obtain ⟨j,_,f⟩ := mismaRacha (show t≤d by omega) vt vd
  have v := acortaUnico (Nat.min_le_right a K) g sd
  rw [f] at v
  exact bajaUnico v

#print axioms exponente
#print axioms bajaUnico
#print axioms unicoRacha
end RamaImpar.Tardia
