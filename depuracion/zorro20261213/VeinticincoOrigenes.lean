/- El factor ocho es necesario para cualquier presupuesto fijo de
   pasos impares, incluso si se permite el extremo derecho. -/
import TamanoRetorno
namespace VeinticincoOrigenes
open Salidas TresUnos RaicesGrafo

def evita (m : Nat) : Nat → Nat → Bool
  | 0,a => decide (a=1 ∨ a=2)
  | n+1,a => decide (a≠m) && evita m n (T a)

theorem chico {m a : Nat} (p : 2<m) (h : a=1 ∨ a=2) (j : Nat) : iterar j a≠m := by
  induction j generalizing a with
  | zero => simp [iterar]; omega
  | succ j ih => exact ih (a:=T a) (by unfold T; split <;> omega)

theorem siempre {m a n : Nat} (p : 2<m) (h : evita m n a=true) (j : Nat) : iterar j a≠m := by
  induction n generalizing a j with
  | zero => exact chico p (by simpa [evita] using h) _
  | succ n ih =>
    simp only [evita,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero => exact h.1
    | succ j => exact ih h.2 j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem inicios {l a j : Nat} (p : Lado l a) (h : iterar j a=25) : 22≤l := by
  have ver : (List.range 22).all (fun n => evita 25 85 (9*n+2) && evita 25 85 (81*n+20))=true :=
    by decide +kernel
  apply Nat.le_of_not_lt
  intro t
  have v := List.all_eq_true.mp ver l (List.mem_range.mpr t)
  rw [Bool.and_eq_true] at v
  rcases p with rfl|rfl
  · exact siempre (by decide : 2<25) v.1 _ h
  exact siempre (by decide : 2<25) v.2 _ h

theorem escala (j a : Nat) : peso j a≤j ∧ 3^peso j a*a≤2^j*iterar j a := by
  induction j generalizing a with
  | zero => simp [peso,iterar]
  | succ j ih =>
    obtain ⟨p,h⟩ := ih (T a)
    have l : 3^(a%2)*a≤2*T a := by
      by_cases e : a%2=0
      · rw [e]; unfold T; split <;> omega
      rw [show a%2=1 by omega]; unfold T; split <;> omega
    rw [peso,iterar,Nat.pow_succ',Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
    refine ⟨by omega,?_⟩
    have u := Nat.mul_le_mul_left (3^peso j (T a)) l
    rw [Nat.mul_left_comm _ 2] at u
    exact Nat.le_trans u (Nat.mul_le_mul_left 2 h)

theorem paso {l a j t : Nat} (h : Lado l a)
    (e : iterar j a=25+3^peso j a*(81*t)) :
    22+72*(3^peso j a*t)≤l := by
  obtain ⟨b,g,eq,w,q⟩ := RachaDerecha.quitar (by decide : 0<25) e
  have c := (escala j b).2
  rw [q,w] at c
  rw [Nat.mul_left_comm] at eq
  rcases h with h|h
  · have v : Lado (b/9) b := Or.inl (by omega)
    have u := inicios v w
    have f : 8*3^peso j a≤2^j := by
      have := Nat.mul_le_mul_left (3^peso j a) (by omega : 200≤b)
      rw [Nat.mul_comm _ 200] at this
      rw [Nat.mul_comm _ 25] at c
      omega
    have := Nat.mul_le_mul_right t f
    rw [Nat.mul_assoc] at this
    omega
  have v : Lado (b/81) b := Or.inr (by omega)
  have u := inicios v w
  have f : 72*3^peso j a≤2^j := by
    have := Nat.mul_le_mul_left (3^peso j a) (by omega : 1800≤b)
    rw [Nat.mul_comm _ 1800] at this
    rw [Nat.mul_comm _ 25] at c
    omega
  have := Nat.mul_le_mul_right t f
  rw [Nat.mul_assoc] at this
  omega

def objetivo (J u : Nat) := 25+3^J*(81*u)
def indice (J u : Nat) := 22+72*(3^J*u)

theorem minimo {J j u l a : Nat} (p : peso j a≤J) (h : Lado l a)
    (e : iterar j a=objetivo J u) : indice J u≤l := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p
  unfold objetivo at e
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^d)] at e
  unfold indice
  rw [Nat.pow_add,Nat.mul_assoc (3^peso j a)]
  exact paso h e

theorem previo {J j u l a : Nat} (p : j≤J) (h : Lado l a)
    (e : iterar j a=objetivo J u) : indice J u≤l :=
  minimo (Nat.le_trans (escala _ _).1 p) h e

theorem exacto (J u : Nat) :
    9*indice J u+2=8*objetivo J u ∧ iterar 3 (9*indice J u+2)=objetivo J u ∧ objetivo J u%3≠0 := by
  have g : 9*indice J u+2=8*objetivo J u := by
    unfold indice objetivo
    rw [Nat.mul_left_comm (3^J) 81]
    omega
  refine ⟨g,by rw [g]; exact TamanoRetorno.pares _ 3,?_⟩
  unfold objetivo
  rw [Nat.mul_left_comm (3^J) 81]
  omega

#print axioms inicios
#print axioms escala
#print axioms paso
#print axioms minimo
#print axioms previo
#print axioms exacto
end VeinticincoOrigenes
