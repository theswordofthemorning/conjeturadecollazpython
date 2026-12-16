/- Si un desplazamiento positivo falla, el peso al terminar los bits
   fijados ya está por encima de una barrera. Sin límite de fecha. -/
import MinimosPeso
namespace CotaPeso
open Salidas TresUnos EntradaDirecta FiltroPeso ClasePeso ContinuidadPeso
open UmbralPeso InduccionTresClases MinimosPeso ContinuarFiltroTres

theorem antes {n i t : Nat} (l : n<2^i*t) : iterar i n<3^(peso i n)*t := by
  induction i generalizing n t with
  | zero => simpa [iterar,peso] using l
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at l
    have e : T n<2^i*(3^(n%2)*t) := by
      rw [Nat.mul_left_comm]
      unfold T
      rcases Nat.mod_two_eq_zero_or_one n with h|h
      · rw [h,Nat.pow_zero]; split <;> omega
      rw [h,Nat.pow_one]; split <;> omega
    rw [abrir,peso,Nat.pow_add,Nat.mul_assoc]
    exact ih e

theorem inferior {n i : Nat} (l : 2^i≤n) (h : n<2*(iterar i n+1)) :
    2^i<4*3^(peso i n) := by
  let b := n/2^i
  have p := Nat.pow_pos (n:=i) (by decide : 0<2)
  have g : 1≤b := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have f : 2^i*b≤n := Nat.mul_div_le n _
  have w : iterar i n<3^(peso i n)*(b+1) := antes (Nat.lt_mul_div_succ n p)
  have d := Nat.mul_le_mul_left (3^(peso i n)) (show b+1≤2*b by omega)
  rw [Nat.mul_left_comm _ 2] at d
  apply Nat.lt_of_mul_lt_mul_right (a:=b)
  rw [Nat.mul_assoc 4]
  omega

theorem alto {a j : Nat} (h : ¬Uniforme a j) :
    2^(15+j)<4*3^(10+peso j (z a)) := by
  apply Classical.byContradiction
  intro v
  apply h
  intro t p
  let b := a+2^j*t
  have g : 2^(15+j)≤k b := by
    unfold b; rw [periodo]
    have := Nat.mul_le_mul_left (2^(15+j)) (show 1≤t by omega)
    rw [Nat.mul_one] at this; omega
  have p1 := Nat.pow_pos (n:=15+j) (by decide : 0<2)
  have l := (Nat.le_log2 (by omega)).mpr g
  have u : 15+j≤plazo (k b) := by
    unfold plazo altura
    have := Nat.le_max_right 20 (k b).log2
    omega
  have w : peso (15+j) (x b)=10+peso j (z a) := by
    have c : z b=z a+2^j*(531441*t) := by
      unfold b z; rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm 531441 (2^j)]
    rw [sumarPeso,(quince b).1,(quince b).2.2.1,c,pesoTrasladado]
  refine Or.inl ⟨15+j,u,Or.inl ?_⟩
  apply Nat.le_of_not_lt
  intro m
  have r := inferior (n:=x b) (i:=15+j) (by unfold x; omega) m
  rw [w] at r
  exact v r

theorem decideClase {j : Nat} (l : 5≤j) (h : j≤384) (a : Nat) :
    Todos (k a) (15+j) ↔ Dos a j :=
  (equiv a j).trans (criterio h (Or.inr l))

theorem arranque {a : Nat} (b : a%16=5) : ¬Hay a 3 := by
  have h : ¬Hay 5 3 := by decide +kernel
  rw [show a=5+2^3*(2*(a/16)) by omega,comparte]
  exact h

theorem alta {a j : Nat} (h : 4≤j) (b : a%16=5)
    (w : ∀ i, 4≤i → i≤j → 9*2^(15+i)≤3^(10+peso i (z a))) :
    ¬Dos a j := by
  have n : ¬Hay a j := by
    rintro ⟨i,l,u⟩
    by_cases c : i<4
    · exact arranque b ⟨i,by omega,u⟩
    have := w i (by omega) l
    unfold Comun Prueba at u
    omega
  obtain ⟨t,v,p⟩ := impar a j
  have e : ¬Hay t j ∧ peso j (z t)=peso j (z a) := by
    rcases v with rfl|rfl
    · exact ⟨n,rfl⟩
    obtain ⟨s,_,f⟩ := respeta a j
    exact ⟨fun g => n (s.mp g),f⟩
  intro c
  have q : Hay t (j+1) := by
    rcases v with rfl|rfl
    · exact c.1
    exact c.2
  obtain ⟨i,l,s⟩ := q
  by_cases u : i≤j
  · exact e.1 ⟨i,u,s⟩
  have m := w j h (Nat.le_refl j)
  unfold Comun Prueba at s
  rw [show i=j+1 by omega,(sucesor t j).2,p,e.2,← Nat.add_assoc 10,
    ← Nat.add_assoc 15,Nat.pow_succ',Nat.pow_succ'] at s
  omega

#print axioms antes
#print axioms arranque
#print axioms alta
#print axioms inferior
#print axioms alto
#print axioms decideClase
end CotaPeso
