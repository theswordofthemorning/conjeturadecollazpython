/- El nivel puede elegirse por el crecimiento observado del prefijo. -/
import PrefijoEnPie
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

theorem cabeAltura {r h k : Nat} (v : iterar h r+1<2^k*(r+1))
    (l : 3^peso h r≤2^(h+k)) : Cabe r h k := by
  intro t m a
  have f := Nat.mul_le_mul_right (9*t) l
  rw [Nat.pow_add] at f
  rw [(alzarNueve h r t).1,Nat.pow_add,
      show 3^peso h r*3^2*t=3^peso h r*(9*t) by rw [Nat.mul_assoc]] at a
  have g : 2^k*(m+1)<2^k*(r+9*2^h*t+1) := by
    rw [Nat.add_right_comm r _ 1,Nat.mul_add (2^k) (r+1),
        show 2^k*(9*2^h*t)=2^h*2^k*(9*t) by ac_rfl]
    omega
  have := (Nat.mul_lt_mul_left (Nat.two_pow_pos k)).mp g
  omega

theorem cabePotencias {r h k : Nat} (l : 3^h<2^(h+k)) : Cabe r h k := by
  intro t m a
  let n := r+9*2^h*t
  have f := techo h n
  change iterar h n+1=_ at a
  rw [a,←Nat.mul_assoc,←Nat.pow_add] at f
  have p := Nat.mul_lt_mul_of_pos_right l (Nat.succ_pos n)
  have := (Nat.mul_lt_mul_left (Nat.two_pow_pos (h+k))).mp (Nat.lt_of_le_of_lt f p)
  omega

theorem cincoTres {h : Nat} (p : 0<h) : 3^h<2^(h+(3*h+4)/5) := by
  by_cases q : 3^h<2^(h+(3*h+4)/5)
  · exact q
  have u := Nat.pow_le_pow_left (Nat.le_of_not_gt q) 5
  rw [←Nat.pow_mul,←Nat.pow_mul] at u
  have v := Nat.pow_lt_pow_left (by decide : 3^5<2^8) (show h≠0 by omega)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 5 h] at v
  exact False.elim (Nat.not_le_of_lt v (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) u))

theorem tresQuintos {r h : Nat} (p : 0<r) (q : 0<h) (e : Firme r h) :
    ∃ H i, h≤H ∧ H≤h+24*((3*h+4)/5)+12 ∧ i<2^(H-h) ∧ Adelanto (r+9*2^h*i) H :=
  segunAltura p e (cabePotencias (cincoTres q))

theorem nivelUno : JuntaNivel 1 2 := by
  intro a b c v o
  obtain ⟨w,f,u⟩ := elegirCifra a 2 c 2 o
  refine ⟨2,w,by decide,f,?_⟩
  intro z
  let t := w+2^2*z
  have g : (a+c*t)%4=2 := u z
  let x := (a+c*t)/4
  have j : a+c*t=2+2^2*x := by unfold x; omega
  have d : b+3^1*c*t=8+2^2*(3*x) := by rw [Nat.pow_one,Nat.mul_assoc]; omega
  change iterar 2 (a+c*t)=iterar 2 (b+3^1*c*t)
  rw [j,d,(alzar 2 2 _).1,(alzar 2 8 _).1]
  have b0 : iterar 2 2=2 ∧ iterar 2 8=2 ∧ peso 2 2=1 ∧ peso 2 8=0 := by decide +kernel
  rw [b0.1,b0.2.1,b0.2.2.1,b0.2.2.2,Nat.pow_zero,Nat.one_mul]

theorem seisMas {r h : Nat} (p : 0<r) (e : Firme r h)
    (v : iterar h r<2*r+1) (l : 3^peso h r≤2^(h+1)) :
    ∃ H i, h≤H ∧ H≤h+6 ∧ i<2^(H-h) ∧ Adelanto (r+9*2^h*i) H :=
  segunNivel p e (cabeAltura (by omega) l) nivelUno (by decide)

#print axioms cabeAltura
#print axioms tresQuintos
#print axioms seisMas
end RamaImpar
