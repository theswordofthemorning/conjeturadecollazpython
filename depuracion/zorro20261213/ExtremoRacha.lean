/- Estabilidad de la unicidad por la propia trayectoria del menor.
   No se presupone de qué lado del origen se encuentra su sitio. -/
import InversaExtrema
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
attribute [local irreducible] iterar peso T

def Solo (n m h : Nat) := Exige n h (peso (h+3) m) (iterar (h+3) m) m

theorem reduce {n m h i : Nat}
    (a : Solo (n+9*2^h*i) (m+2^(h+3)*i) h) : Solo n m h := by
  unfold Solo at *
  rw [(alzar _ _ _).1,(alzar _ _ _).2] at a
  exact quitaIndice a

theorem anterior {n m h : Nat} (o : iterar (h+3) m%2=1)
    (e : Solo n m (h+1)) : Solo n m h := by
  intro z j l v
  have a : Alcanza (h+1) (peso (h+1+3) m) (iterar (h+1+3) m) z (j+1) := by
    unfold Alcanza
    rw [show h+1+3=h+3+1 by omega,(ultimo j z).1,(ultimo j z).2,
        (ultimo (h+3) m).1,(ultimo (h+3) m).2,v.1,o,Nat.add_sub_add_right,
        Nat.pow_succ' (m:=2) (n:=j),Nat.mul_assoc,Nat.pow_succ 2 h]
    have := v.2
    exact ⟨rfl,by omega,by omega⟩
  have := e z _ l a
  omega

theorem recorta {n m H a K : Nat} (l : a≤K) (r : 2^K∣iterar (H+3) m+1)
    (e : Solo n m (H+K)) : Solo n m (H+a) := by
  induction l with
  | refl => exact e
  | @step k d ih =>
    have g := (racha _ _).mpr r k (by omega)
    rw [←Salidas.sumar,show H+3+k=H+k+3 by omega] at g
    exact ih (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k≤k+1)) r) (anterior g e)

theorem extiende {n m H B K a : Nat}
    (w : H+2≤peso (H+3) m+B) (p : 2≤peso (H+3) m)
    (b : 2^(K+1)*3^B<3^(K+1)) (r : 2^a∣iterar (H+3) m+1)
    (e : Solo n m (H+min a K)) : Solo n m (H+a) := by
  intro z j l v
  rw [show H+a+3=H+3+a by omega,Salidas.sumar,sumaPesos,pesoUnos r] at v
  obtain ⟨i,u,t⟩ := retrocesoRacha w p r (escalaRacha b) v
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) r
  have g := e z i l
  rw [show H+min a K+3=H+3+min a K by omega,Salidas.sumar,sumaPesos,pesoUnos d] at g
  have := g t
  omega

theorem mueve (n m H i K t : Nat) :
    n+9*2^H*(i+2^K*t)=n+9*2^H*i+9*2^(H+K)*t ∧
    m+2^(H+3)*(i+2^K*t)=m+2^(H+3)*i+2^(H+K+3)*t := by
  rw [show H+K+3=H+3+K by omega,Nat.pow_add 2 H K,Nat.pow_add 2 (H+3) K,
    Nat.mul_add,Nat.mul_add]
  constructor <;> ac_rfl

theorem estable {n m H B K k t a : Nat} (w : H+2≤peso (H+3) m+B)
    (p : 2≤peso (H+3) m) (b : 2^(K+1)*3^B<3^(K+1))
    (r : 2^K∣iterar (H+3) (m+2^(H+3)*k)+1)
    (s : ∀ i, Solo (n+9*2^H*k+9*2^(H+K)*i) (m+2^(H+3)*k+2^(H+K+3)*i) (H+K))
    (u : 2^a∣iterar (H+3) (m+2^(H+3)*t)+1) :
    Solo (n+9*2^H*t) (m+2^(H+3)*t) (H+a) := by
  apply extiende (by rwa [(alzar _ _ _).2]) (by rwa [(alzar _ _ _).2]) b u
  let d := k+2^K*t
  have l : t≤d := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos K)) (by unfold d; omega)
  have g : 2^K∣iterar (H+3) (m+2^(H+3)*d)+1 := by
    rw [(alzar _ _ _).1,Nat.add_right_comm,Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm _ (2^K)]
    rw [(alzar _ _ _).1,Nat.add_right_comm] at r
    exact Nat.dvd_add r (Nat.dvd_mul_right _ _)
  have i := s t
  rw [←(mueve n m H k K t).1,←(mueve n m H k K t).2] at i
  have v := recorta (Nat.min_le_right a K) g i
  have h := Nat.dvd_sub (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right a K)) g)
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) u)
  rw [(alzar _ _ _).1,(alzar _ _ _).1,Nat.add_sub_add_right,
      Nat.add_sub_add_left,←Nat.mul_sub] at h
  have c : Nat.Coprime (2^(min a K)) (3^(peso (H+3) m)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨j,e⟩ := c.dvd_of_dvd_mul_left h
  have r1 : d=t+2^min a K*j := by omega
  change Solo (n+9*2^H*d) (m+2^(H+3)*d) (H+min a K) at v
  rw [r1,(mueve n m H t (min a K) j).1,(mueve n m H t (min a K) j).2] at v
  exact reduce v

#print axioms estable
end RamaImpar.Extremos
