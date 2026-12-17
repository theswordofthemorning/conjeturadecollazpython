/- Excursión del término aditivo. Una caída grande del multiplicador
   o el cuadrado de las contribuciones truncadas paga el cruce. -/
import FlechaOmitida
namespace CuadradoAditivo
open Salidas PalabrasExcursion TiempoTecho SumaParidades
variable {j h t x b : Nat}

def cargo (x h j : Nat) := 2^j*3^(cuenta h x-cuenta j x)

theorem factor (a : Nat) (f : Nat → Nat) (n : Nat) :
    a*suma f n=suma (fun i => a*f i) n := by
  induction n with
  | zero => simp [suma]
  | succ n ih => rw [suma,Nat.mul_add,ih,suma]

theorem aumenta (w : j≤h) : cuenta j x≤cuenta h x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [ContraccionParidades.suma]
  omega

theorem escala (x h : Nat) :
    suma (cargo x (h+1)) (h+1)=
    3^(iterar h x%2)*(suma (cargo x h) h+2^h) := by
  have z : suma (cargo x (h+1)) h=3^(iterar h x%2)*suma (cargo x h) h := by
    rw [factor]
    have e (j : Nat) (t : j<h) : cargo x (h+1) j=3^(iterar h x%2)*cargo x h j := by
      have := aumenta (x:=x) (Nat.le_of_lt t)
      rw [cargo,cargo,BalanceImpares.anadir,show cuenta h x+iterar h x%2-cuenta j x=
        iterar h x%2+(cuenta h x-cuenta j x) by omega,Nat.pow_add]
      ac_rfl
    apply Nat.le_antisymm
    · exact comparar fun j t => Nat.le_of_eq (e j t)
    exact comparar fun j t => Nat.le_of_eq (e j t).symm
  rw [suma,z,Nat.mul_add,cargo,BalanceImpares.anadir,Nat.add_sub_cancel_left,Nat.mul_comm (2^h)]

theorem lineal (x h : Nat) :
    2^h*iterar h x≤3^cuenta h x*x+suma (cargo x h) h := by
  induction h with
  | zero => simp [suma,iterar,cuenta]
  | succ h ih =>
    have e : 2*T (iterar h x)≤3^(iterar h x%2)*(iterar h x+1) := by
      by_cases p : iterar h x%2=0
      · rw [p,T,if_pos p]; omega
      rw [T,if_neg p,show iterar h x%2=1 by omega]
      omega
    have a := Nat.mul_le_mul_left (2^h) e
    have v := Nat.mul_le_mul_left (3^(iterar h x%2)) ih
    rw [Nat.pow_succ,Salidas.sumar h 1,escala,BalanceImpares.anadir,Nat.pow_add]
    change 2^h*2*T (iterar h x)≤_
    grind

def grande (f : Nat → Nat) (b i : Nat) := if b≤f i then 1 else 0
def chico (f : Nat → Nat) (b i : Nat) := if b≤f i then 0 else f i

theorem cuadrado {f : Nat → Nat} (p : b≤suma f h) :
    b^2≤b^2*suma (grande f b) h+(suma (chico f b) h)^2 := by
  by_cases g : ∃ i, i<h ∧ b≤f i
  · obtain ⟨i,v,t⟩ := g
    have a := termino (grande f b) v
    rw [grande,if_pos t] at a
    have := Nat.mul_le_mul_left (b^2) a
    omega
  have w : suma f h≤suma (chico f b) h := comparar fun i v => by
    rw [chico,if_neg (fun t => g ⟨i,v,t⟩)]
    exact Nat.le_refl _
  exact Nat.le_add_left_of_le (Nat.pow_le_pow_left (Nat.le_trans p w) 2)

theorem cruce (p : 3^cuenta h x*(x+t)≤2^h*iterar h x) :
    let b := 3^cuenta h x*t
    b^2≤b^2*suma (grande (cargo x h) b) h+(suma (chico (cargo x h) b) h)^2 := by
  have := lineal x h
  rw [Nat.mul_add] at p
  exact cuadrado (by omega : 3^cuenta h x*t≤suma (cargo x h) h)

end CuadradoAditivo
#print axioms CuadradoAditivo.escala
#print axioms CuadradoAditivo.lineal
#print axioms CuadradoAditivo.cuadrado
#print axioms CuadradoAditivo.cruce
