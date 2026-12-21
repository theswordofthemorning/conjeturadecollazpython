import ImponeDos
import ConstruyeSocio

/- Alineación desde -m, paso par final y visitante de k impares.
   Se resuelve en la fecha posterior sin anticipar su paridad. -/
namespace FinalDos
open Salidas Reinicios ImparesSocio
variable {a x h k d m w V i Z y v t : ℕ}

theorem impares (e : x+1=2^a*v) : peso a x=a := by
  induction a generalizing x v with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ',mul_assoc] at e
    have f : x%2=1 := by omega
    have c : T x+1=2^a*(3*v) := by
      rw [mul_left_comm]
      unfold T
      split <;> omega
    rw [peso,ih c,f,add_comm]

def remate (a d m Z : ℕ) :=
  2^a ∣ Z+1 ∧ 2^(d+1) ∣ iterar a Z + m

theorem arma (p : llega k d m) (a N : ℕ) : ∃ Z>N, remate a d m Z := by
  have f := p.1
  obtain ⟨b,l⟩ := resuelve ((show Nat.Coprime 3 2 by decide).pow a (d+1))
    (by positivity) (m-1)
  let v := b+2^(d+1)*(N+2)
  have c : N+2≤v := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<2^(d+1) by positivity))
    (Nat.le_add_left _ b)
  have r : v≤2^a*v := Nat.le_mul_of_pos_left _ (by positivity)
  let Z := 2^a*v-1
  have e : Z+1=2^a*v := by unfold Z;omega
  have s := racha e
  refine ⟨Z,by omega,⟨v,e⟩,?_⟩
  have z : iterar a Z+m=3^a*b+(m-1)+2^(d+1)*(3^a*(N+2)) := by
    rw [show v=b+2^(d+1)*(N+2) from rfl,mul_add,mul_left_comm (3^a) (2^(d+1))] at s
    omega
  rw [z]
  exact dvd_add l (dvd_mul_right _ _)

theorem final_par (p : llega k d m) (h : remate a d m Z) :
    peso (a+d) Z=k+a ∧ 2*3^k ∣ iterar (a+d) Z+2 := by
  obtain ⟨⟨v,r⟩,u,e⟩ := h
  rw [pow_succ,mul_assoc] at e
  have b := misma_paridad e
  have g := PuenteFases.traslado _ _ _ _ p.1 e
  rw [p.2.1,p.2.2] at g
  rw [Cota.sumaPeso,impares r,b,p.2.2,add_comm a k,sumar]
  exact ⟨rfl,u,g.trans (by ring)⟩

theorem llegada (hk : 1≤k) (h : 2*3^k ∣ V+2) :
    V%2=0 ∧ ∃ y>0, 2^k ∣ y+1 ∧ iterar k y=T V ∧
      2*3^k*(y+1)=2^k*(V+2) := by
  obtain ⟨b,e⟩ := h
  have l : 0<b := by by_contra! a;rw [show b=0 by omega,mul_zero] at e;omega
  have m : 2≤2^k := Nat.pow_le_pow_right (show 0<2 by decide) hk
  have n := le_trans m (Nat.le_mul_of_pos_right (2^k) l)
  let y := 2^k*b-1
  have s : y+1=2^k*b := by unfold y;omega
  rw [mul_assoc] at e
  have t : V%2=0 := by omega
  refine ⟨t,y,by omega,⟨b,s⟩,?_,?_⟩
  · have w := racha s
    rw [T,ite_eq_left t]
    omega
  · rw [s,e]
    ring

#print axioms impares
#print axioms arma
#print axioms final_par
#print axioms llegada
end FinalDos
