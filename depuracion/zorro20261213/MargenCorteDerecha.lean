/- Tamaño de y en la primera fecha en que la pendiente permite un corte.
   Cada paso par anterior aporta a lo sumo 108 en las unidades iniciales. -/
import InduccionRacha
namespace MargenCorteDerecha
open Salidas TresUnos EntradaDirecta

def Cruza (y i : Nat) := 108*3^(peso i y)<2^i
def Primero (y i : Nat) := Cruza y i ∧ ∀ j, j<i → ¬Cruza y j

theorem pesoPaso (i y : Nat) : peso (i+1) y=peso i y+iterar i y%2 := by
  rw [sumarPeso]
  simp [peso]

theorem error {y i : Nat} (a : ∀ j, j<i → ¬Cruza y j) :
    2^i*(iterar i y+1)≤3^(peso i y)*(y+1+108*(i-peso i y)) := by
  induction i with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have f := ih (fun j p => a j (by omega))
    have l := IntervaloVisitantes.limite i y
    have r : 2^i≤108*3^(peso i y) := Nat.le_of_not_gt (a i (by omega))
    rw [pesoPaso,sumar i 1,Nat.pow_succ,Nat.mul_assoc]
    change 2^i*(2*(T (iterar i y)+1))≤_
    rcases Nat.mod_two_eq_zero_or_one (iterar i y) with p|p
    · rw [p,Nat.add_zero (peso i y),show i+1-peso i y=i-peso i y+1 by omega,
        show 2*(T (iterar i y)+1)=iterar i y+1+1 by unfold T; split <;> omega,
        Nat.mul_add 108,Nat.mul_one,← Nat.add_assoc,
        Nat.mul_add (3^_),Nat.mul_add (2^i),Nat.mul_one,Nat.mul_comm _ 108]
      omega
    rw [p,Nat.add_sub_add_right,Nat.pow_succ',
        show 2*(T (iterar i y)+1)=3*(iterar i y+1) by unfold T; split <;> omega,
        Nat.mul_left_comm (2^i),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ f

theorem margen {k i : Nat} (p : Primero (81*k+20) i) :
    12*(iterar i (81*k+20)+1)≤9*k+2+12*(i-peso i (81*k+20)) := by
  have a := Nat.mul_lt_mul_of_pos_right p.1
    (show 0<iterar i (81*k+20)+1 by omega)
  have b := Nat.lt_of_lt_of_le a (error p.2)
  rw [Nat.mul_comm 108,Nat.mul_assoc] at b
  have t := Nat.lt_of_mul_lt_mul_left b
  omega

theorem suficiente {k i : Nat} (p : Primero (81*k+20) i)
    (g : 3^(peso i (81*k+20))*(36+1296*(i-peso i (81*k+20))) ≤
      (2^i-108*3^(peso i (81*k+20)))*(9*k+2)) :
    12*(iterar i (81*k+20)+1)≤9*k+2 := by
  have a := Nat.mul_le_mul_left 12 (error p.2)
  rw [Nat.mul_left_comm 12 (2^i),Nat.mul_left_comm 12 (3^_),
      show 12*(81*k+20+1+108*(i-peso i (81*k+20)))=
        108*(9*k+2)+(36+1296*(i-peso i (81*k+20))) by omega,
      Nat.mul_add (3^_),← Nat.mul_assoc (3^_),Nat.mul_comm (3^_) 108] at a
  have l := Nat.mul_le_mul_right (9*k+2) (Nat.le_of_lt p.1)
  rw [Nat.sub_mul] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=i))
  omega

theorem grandes {k i : Nat} (h : 510≤k) (b : i≤31) (p : Primero (81*k+20) i) :
    12*(iterar i (81*k+20)+1)≤9*k+2 := by
  have tabla : ∀ i ∈ List.range 32, ∀ w ∈ List.range (i+1), 108*3^w<2^i →
      3^w*(36+1296*(i-w)) ≤ (2^i-108*3^w)*(9*510+2) := by decide +kernel
  have l := IntervaloVisitantes.limite i (81*k+20)
  exact suficiente p (Nat.le_trans (tabla i (List.mem_range.mpr (by omega)) _
      (List.mem_range.mpr (by omega)) p.1) (Nat.mul_le_mul_left _ (by omega)))

#print axioms error
#print axioms margen
#print axioms suficiente
#print axioms grandes
end MargenCorteDerecha
