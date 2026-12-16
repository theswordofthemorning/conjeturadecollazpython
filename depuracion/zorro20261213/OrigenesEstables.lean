/- Segunda órbita de referencia. En el extremo izquierdo de índice 50 la
   llegada es única, por lo que también se controla el peso de ese borde. -/
import VeinticincoOrigenes
namespace OrigenesEstables
open Salidas RaicesGrafo TresUnos VeinticincoOrigenes

set_option maxRecDepth 15000 in
set_option maxHeartbeats 32000000 in
theorem inicios {l a j : Nat} (p : Lado l a) (h : iterar j a=85) :
    50<l ∨ (l=50 ∧ a=452 ∧ j=4) := by
  have ver : (List.range 50).all (fun n => evita 85 108 (9*n+2) && evita 85 108 (81*n+20))=true :=
    by decide +kernel
  have e : 50≤l := by
    apply Nat.le_of_not_lt
    intro t
    have v := List.all_eq_true.mp ver l (List.mem_range.mpr t)
    rw [Bool.and_eq_true] at v
    rcases p with rfl|rfl
    · exact siempre (by decide : 2<85) v.1 _ h
    exact siempre (by decide : 2<85) v.2 _ h
  rcases Nat.eq_or_lt_of_le e with u|u
  · subst l
    rcases p with rfl|rfl
    · refine Or.inr ⟨rfl,rfl,?_⟩
      by_cases b : j≤4
      · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
        all_goals first | rfl | exact False.elim ((by decide : ¬_) h)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5≤j)
      rw [sumar] at h
      exact False.elim (siempre (by decide : 2<85)
        (by decide : evita 85 8 (iterar 5 452)=true) d h)
    exact False.elim (siempre (by decide : 2<85) (by decide +kernel : evita 85 108 4070=true) j h)
  exact Or.inl u

theorem paso {l a j t : Nat} (h : Lado l a)
    (e : iterar j a=85+3^peso j a*(81*t)) :
    50+48*(3^peso j a*t)≤l := by
  obtain ⟨b,g,eq,w,q⟩ := RachaDerecha.quitar (by decide : 0<85) e
  have c := (escala j b).2
  rw [q,w,Nat.mul_comm _ 85] at c
  rw [Nat.mul_left_comm] at eq
  rcases h with h|h
  · have v : Lado (b/9) b := Or.inl (by omega)
    rcases inicios v w with u|⟨_,rfl,rfl⟩
    · have f : 16*3^peso j a≤3*2^j := by
        have := Nat.mul_le_mul_left (3^peso j a) (by omega : 461≤b)
        rw [Nat.mul_comm _ 461] at this
        omega
      have := Nat.mul_le_mul_right t f
      rw [Nat.mul_assoc,Nat.mul_assoc] at this
      omega
    rw [← q,show peso 4 452=1 by decide]
    omega
  have v : Lado (b/81) b := Or.inr (by omega)
  have u := inicios v w
  have f : 48*3^peso j a≤2^j := by
    have := Nat.mul_le_mul_left (3^peso j a) (by omega : 4080≤b)
    rw [Nat.mul_comm _ 4080] at this
    omega
  have := Nat.mul_le_mul_right t f
  rw [Nat.mul_assoc] at this
  omega

def destino (J u : Nat) := 85+3^J*(81*u)
def sitio (J u : Nat) := 50+48*(3^J*u)

theorem minimo {J j u l a : Nat} (p : peso j a≤J) (h : Lado l a)
    (e : iterar j a=destino J u) : sitio J u≤l := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p
  unfold destino at e
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (3^d)] at e
  unfold sitio
  rw [Nat.pow_add,Nat.mul_assoc (3^peso j a)]
  exact paso h e

theorem exacto (J u : Nat) :
    3*(9*sitio J u+2)+4=16*destino J u ∧ destino J u%9=4 ∧
    iterar 3 (9*sitio J u+2)=2*destino J u ∧ iterar 4 (9*sitio J u+2)=destino J u := by
  unfold destino sitio
  rw [Nat.mul_left_comm (3^J) 81]
  rw [show 9*(50+48*(3^J*u))+2=452+2^4*(27*(3^J*u)) by omega,
    show 2^4*(27*(3^J*u))=2^3*(54*(3^J*u)) by omega,trasladar,
    show 2^3*(54*(3^J*u))=2^4*(27*(3^J*u)) by omega,trasladar,
    show iterar 3 452=170 by decide,show peso 3 452=1 by decide,
    show iterar 4 452=85 by decide,show peso 4 452=1 by decide]
  omega

#print axioms inicios
#print axioms paso
#print axioms minimo
#print axioms exacto
end OrigenesEstables
