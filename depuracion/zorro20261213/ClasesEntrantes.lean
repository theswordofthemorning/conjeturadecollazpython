/- Decisión exacta para la fuente de la bifurcación 3p. -/
import FuenteEntrante
namespace ClasesEntrantes
open FuenteEntrante IndiceTerminal InduccionImpares
variable {p a u l H L : Nat}

def Sirve (a u : Nat) :=
  6≤a ∨ (a=5 ∧ Q a u%3=1) ∨ Q a u%27=7 ∨ (1≤a ∧ Q a u%27=17)

theorem grande (d : Datos p a u) (g : 6≤a) : fuente a u<3*p+1 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le g
  have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) b)
  have t := d.1
  rw [Nat.pow_add,Nat.mul_assoc] at t
  unfold fuente Q
  rw [show 6+b+2=8+b by omega,Nat.pow_add,Nat.mul_assoc (2^8)]
  omega

theorem rangos (d : Datos p a u) (g : a≤5) :
    Q a u<27*p+7 ∧ (2*Q a u<27*p+7 ↔ 1≤a) ∧
    (Q a u≤3*p+1 ↔ a=5) ∧ 3*p+1<2*Q a u := by
  have t := d.1
  unfold Q
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem decision {b : Nat} (g : a≤5) (e : 2*b-1=3*l ∨ 2*b-1=6*l+1)
    (y : 0<b) (z : b<27*p+7 ∧ (2*b<27*p+7 ↔ 1≤a) ∧
    (b≤3*p+1 ↔ a=5) ∧ 3*p+1<2*b) :
    codigo l<2*p+1 ↔ 6≤a ∨ (a=5 ∧ b%3=1) ∨ b%27=7 ∨ (1≤a ∧ b%27=17) := by
  unfold codigo
  rcases e with e|e <;> split <;> omega

theorem clasificar (d : Datos p a u) (q : Indice (fuente a u) l) :
    codigo l<2*p+1 ↔ Sirve a u := by
  have e := q.2.2
  by_cases g : 6≤a
  · have := grande d g
    exact iff_of_true (by unfold codigo; split <;> omega) (Or.inl g)
  have z := rangos d (by omega)
  exact decision (b:=Q a u) (by omega) e (by omega) z

theorem descenso (d : Datos p a u) (b : Sirve a u) (g : p<L) (h : a+1≤H) :
    Menor (2*p+1) L H := by
  obtain ⟨l,q⟩ := (rama d).2
  exact FuenteEntrante.menor d q ((clasificar d q).mpr b) g h

theorem altura {h : Nat} (d : Datos p a u) (g : 6≤h) (k : p<2^(h+1)) : a+1≤h := by
  have b : 8*2^h≤3^h := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [Nat.pow_add 2,Nat.pow_add 3,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have e := d.1
  have l : 0<u := by by_cases z : u=0; rw [z,Nat.mul_zero] at e <;> omega; omega
  have := Nat.le_mul_of_pos_right (3^a) l
  rw [Nat.pow_succ'] at k
  by_cases f : h≤a
  · have := Nat.pow_le_pow_right (show 0<3 by decide) f
    omega
  omega

theorem franja {h : Nat} (d : Datos p a u) (b : Sirve a u)
    (g : 6≤h) (k : p<2^(h+1)) : Menor (2*p+1) (p+1) h :=
  descenso d b (by omega) (altura d g k)

end ClasesEntrantes
#print axioms ClasesEntrantes.grande
#print axioms ClasesEntrantes.clasificar
#print axioms ClasesEntrantes.descenso
#print axioms ClasesEntrantes.franja
