import RelojSeis

/-! En el sitio izquierdo, al gastar un impar más sólo aparece M.
El control de la apertura separa el camino directo de todos los desvíos. -/
namespace UnicaSeis
open Salidas Reinicios FechaImpar CuatroImpares IdentidadBase RelojSeis
open RachaInversa
set_option maxHeartbeats 400000000
set_option maxRecDepth 4096

def izquierda : Datos :=
  ⟨1076885558738335,3206175906594816,1867168932297745,3^33,33,19⟩

theorem datos : limites izquierda=true := by decide +kernel
theorem desvios : ramas izquierda 40 2 3=true := by decide +kernel

def camino : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | f+1,v,y,b,j =>
    if 3^v*1076885558738335<2^v*(y+1) ∧ 3^v*3206175906594816≤2^v*b then true
    else if v=0 then decide
      ((1076885558738335≤y ∧ 3206175906594816≤b) ∨ (y=756331146877951 ∧ b=2^51 ∧ j=51))
    else decide (1076885558738335≤y ∧ 3206175906594816≤b ∧ b%3=0) &&
      camino f v (2*y) (2*b) (j+1) &&
      (if y%3=2 then camino f (v-1) ((2*y-1)/3) (2*(b/3)) (j+1) else true)

variable {k z m j l i x y b v : Nat}

theorem correcto (f : Nat) (ok : camino f v y b i=true)
    (mn : m<1076885558738335+3206175906594816*k)
    (e : iterar j m=y+b*k) (p : peso j m≤v) : m=M k ∧ j+i=51 := by
  induction f generalizing j v y b i with
  | zero => simp [camino] at ok
  | succ f ih =>
    rw [camino] at ok
    split at ok
    · rename_i final
      have u := cota_cupo p
      have h := Nat.mul_le_mul_right k final.2
      rw [e,Nat.add_right_comm y,Nat.mul_add,← Nat.mul_assoc (2^v) b] at u
      have w := final.1
      have r := Nat.mul_le_mul_left (3^v) (show m+1≤1076885558738335+3206175906594816*k from mn)
      rw [Nat.mul_add (3^v) 1076885558738335,← Nat.mul_assoc (3^v) 3206175906594816] at r
      omega
    split at ok
    · rename_i cero
      rw [decide_eq_true_eq] at ok
      rcases ok with seguro|hecho
      · have u := visita_mitad (l:=j) (m:=m) (by omega)
        have h := Nat.mul_le_mul_right k seguro.2
        omega
      obtain ⟨rfl,rfl,rfl⟩ := hecho
      cases j with
      | zero => rw [iterar] at e; exact ⟨e,rfl⟩
      | succ j =>
        rw [peso] at p
        rw [iterar] at e
        have u := visita_mitad (l:=j) (m:=T m) (by omega)
        rw [e] at u
        unfold T at u
        rw [if_pos (by omega)] at u
        omega
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    cases j with
    | zero =>
      rw [iterar] at e
      have h := Nat.mul_le_mul_right k ok.1.1.2.1
      omega
    | succ j =>
      rw [ultimo,T] at e
      rw [peso_ultimo] at p
      rw [show j+1+i=j+(i+1) by omega]
      split at e
      · exact ih ok.1.2 (by rw [Nat.mul_assoc]; omega) (by omega)
      have div : 3*((b/3)*k)=b*k := by
        rw [← Nat.mul_assoc,show 3*(b/3)=b by omega]
      have r := ok.2
      rw [if_pos (by omega)] at r
      exact ih r (by rw [Nat.mul_assoc]; omega) (by omega)

theorem directa : camino 64 33 1867168932297745 (3^33) 0=true := by decide +kernel

theorem primera (mn : m<n (P k)) (e : iterar j m=Z k) (p : peso j m≤33) :
    m=M k ∧ j=51 := by
  rw [show n (P k)=1076885558738335+3206175906594816*k by unfold n P; omega] at mn
  exact correcto 64 directa mn e p

end UnicaSeis
#print axioms UnicaSeis.primera
#print axioms UnicaSeis.desvios
