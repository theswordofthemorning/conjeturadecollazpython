/- Hasta 31 pasos, desde k=43 basta el peso para saber si se ha alcanzado
   el corte. Se certifica el primer cruce, sin exigir la vuelta posterior. -/
import MargenCorteDerecha
namespace PesoCorteDerecha
open Salidas TresUnos RaicesGrafo InduccionRacha MargenCorteDerecha

def verificar (x : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,i,z,w => decide (108*3^w<2^i → 12*(z+1)≤x)
  | d+1,i,z,w => if 108*3^w<2^i then decide (12*(z+1)≤x)
    else verificar x d (i+1) (T z) (w+z%2)

theorem control {k d i j : Nat} (p : Primero (81*k+20) j) (a : i≤j) (b : j≤i+d)
    (v : verificar (9*k+2) d i (iterar i (81*k+20)) (peso i (81*k+20))=true) :
    12*(iterar j (81*k+20)+1)≤9*k+2 := by
  induction d generalizing i with
  | zero =>
    rw [show i=j by omega,verificar] at v
    exact of_decide_eq_true v p.1
  | succ d ih =>
    by_cases t : i=j
    · subst i
      rw [verificar,if_pos (show 108*3^(peso j (81*k+20))<2^j from p.1)] at v
      exact of_decide_eq_true v
    rw [verificar,if_neg (show ¬108*3^(peso i (81*k+20))<2^i from p.2 i (by omega))] at v
    apply ih (i:=i+1) (by omega) (by omega)
    rw [pesoPaso,sumar i 1]
    exact v

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem tabla : (List.range 467).all (fun t =>
    verificar (9*(t+43)+2) 31 0 (81*(t+43)+20) 0)=true := by decide +kernel

theorem primero {k i : Nat} (h : 43≤k) (b : i≤31) (p : Primero (81*k+20) i) :
    12*(iterar i (81*k+20)+1)≤9*k+2 := by
  by_cases c : 510≤k
  · exact grandes c b p
  have t := List.all_eq_true.mp tabla (k-43) (List.mem_range.mpr (by omega))
  rw [show k-43+43=k by omega] at t
  exact control p (Nat.zero_le _) b t

def PorPeso (k H : Nat) := ∃ i, i≤H ∧ Cruza (81*k+20) i

theorem positivo {x : Nat} (h : 0<x) (i : Nat) : 0<iterar i x := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [sumar i 1]
    change 0<T (iterar i x)
    unfold T; split <;> omega

theorem exacto {k H : Nat} (h : 43≤k) (t : H≤31) : Corte k H ↔ PorPeso k H := by
  constructor
  · rintro ⟨i,b,p,_⟩
    exact ⟨i,b,p⟩
  rintro ⟨i,b,p⟩
  obtain ⟨j,a,f,v⟩ := minimo (P:=Cruza (81*k+20)) p
  exact ⟨j,by omega,f,positivo (by omega) _,primero h (by omega) ⟨f,v⟩⟩

theorem borde : PorPeso 42 29 ∧ ¬Corte 42 29 := by
  refine ⟨⟨29,by decide,?_⟩,?_⟩
  · unfold Cruza; decide +kernel
  have t : ∀ i ∈ List.range 30, 9*42+2<12*(iterar i (81*42+20)+1) := by decide +kernel
  rintro ⟨i,b,_,_,p⟩
  exact Nat.not_le_of_gt (t i (List.mem_range.mpr (by omega))) p

#print axioms tabla
#print axioms primero
#print axioms exacto
#print axioms borde
end PesoCorteDerecha
