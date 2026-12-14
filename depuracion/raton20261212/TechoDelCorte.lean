/- El valor de la órbita se recupera por redondeo superior si cada sufijo tiene
   a lo sumo la mitad de entradas impares. -/
import PrefijoControlado

namespace Camaleonas
open Salidas TresUnos

def SufijosBajos (a y : Nat) := ∀ t, t≤a → 2*peso a y+t≤a+2*peso t y

theorem bajos_de_franja {a y : Nat} (hf : Franja a y (2*a-5*peso a y)) :
    SufijosBajos a y := by
  intro t ht
  have := (hf a (Nat.le_refl _)).1
  have := (hf t ht).2
  omega

theorem correccion_corte {a y : Nat} (hb : SufijosBajos a y) :
    2^a*iterar a y + 3^(peso a y)*2^(a-2*peso a y) ≤ 3^(peso a y)*y + 2^a := by
  induction a generalizing y with
  | zero => simp [iterar,peso]
  | succ a ih =>
    have hl := hb 0 (Nat.zero_le _)
    rw [peso,peso] at hl
    have hu : SufijosBajos a (T y) := by
      intro t ht
      have := hb (t+1) (by omega)
      rw [peso,peso] at this
      omega
    have hsuf := hu 0 (Nat.zero_le _)
    rw [peso] at hsuf
    have ha := ih hu
    rw [iterar,peso,Nat.pow_succ 2 a]
    by_cases he : y%2=0
    · have ht : 2*T y=y := by unfold T; rw [if_pos he]; omega
      rw [he,Nat.add_zero,show a+1-2*peso a (T y)=a-2*peso a (T y)+1 by omega,
          Nat.pow_succ 2 (a-_)]
      have hs : 3^peso a (T y)*y=2*(3^peso a (T y)*T y) := by rw [Nat.mul_left_comm,ht]
      rw [hs]
      grind
    · have ht : 2*T y=3*y+1 := by unfold T; rw [if_neg he]; omega
      let z := 2^(a+1-2*(peso a (T y)+1))
      have hz : 1≤z := Nat.pow_pos (by decide)
      have h₁ : 2^(a-2*peso a (T y))=z*2 := by
        unfold z
        rw [←Nat.pow_succ]
        congr 1
        omega
      have h₂ := Nat.mul_le_mul_left (3^peso a (T y)) hz
      have h₃ := congrArg (fun n => (3^peso a (T y))*n) ht
      rw [show y%2=1 by omega,Nat.pow_succ 3]
      rw [h₁] at ha
      change 2^a*2*iterar a (T y) + 3^(peso a (T y))*3*z ≤ _
      grind

theorem techo_corte {a y : Nat} (hb : SufijosBajos a y) :
    3^(peso a y)*y ≤ 2^a*iterar a y ∧ 2^a*iterar a y < 3^(peso a y)*y+2^a := by
  have := correccion_corte hb
  have : 0<3^(peso a y)*2^(a-2*peso a y) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact ⟨(Dirigir.producto a y).1,by omega⟩

theorem corte_acotado {a y A : Nat} (hb : SufijosBajos a y) :
    iterar a y≤A ↔ 3^(peso a y)*y ≤ 2^a*A := by
  obtain ⟨h₁,h₂⟩ := techo_corte hb
  constructor
  · intro h; exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ h)
  intro h
  apply Nat.le_of_not_gt
  intro ha
  have hu := Nat.mul_le_mul_left (2^a) ha
  rw [Nat.mul_succ] at hu
  omega

#print axioms correccion_corte
#print axioms techo_corte
#print axioms corte_acotado
end Camaleonas
