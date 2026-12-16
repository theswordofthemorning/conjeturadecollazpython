/- Criterio exacto para prescindir también de los puentes de una
   familia de índices. Se deja cada origen sujeto sólo a su hoja. -/
import RedGiroY
namespace RecorteGiroY
open GiroY TerminalesHuella RedHuellas ComponenteTerminal Salidas
open FechaGiroY SustituirY RedGiroY

inductive Recorte (L H : Nat) (D : Nat → Prop) : Nat → Nat → Prop where
  | izquierda {l s : Nat} : l<L → Hojas H (9*l+2) s → Recorte L H D (9*l+2) s
  | inicial {n s : Nat} : n<L → Hoja (81*n+20) s → Recorte L H D (81*n+20) s
  | completa {n s : Nat} : n<L → ¬D n → Hojas H (81*n+20) s → Recorte L H D (81*n+20) s
  | vuelta {x y : Nat} : Recorte L H D x y → Recorte L H D y x
  | unir {x y z : Nat} : Recorte L H D x y → Recorte L H D y z → Recorte L H D x z

variable {L H n m x y e c : Nat} {D : Nat → Prop}

def Cumple (L H : Nat) (D : Nat → Prop) :=
  ∀ n e c m, D n → n<L → Giro e c n m → L≤izquierda c n → e+3≤H → m<L →
    Recorte L H D (marca c n) (81*m+20)

theorem expandir (u : Recorte L H D x y) : Red L H x y := by
  induction u with
  | izquierda h p => exact .hoja h (Or.inl rfl) p
  | inicial h p => exact .hoja h (Or.inr rfl) ⟨0,Nat.zero_le _,p⟩
  | completa h _ p => exact .hoja h (Or.inr rfl) p
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem criterio (u : ∀ n, D n → n<L → Corta L H n) :
    (∀ x y, Red L H x y ↔ Recorte L H D x y) ↔ Cumple L H D := by
  constructor
  · intro v n e c m _ k g _ h j
    obtain ⟨t,p,q⟩ := FechaGiroY.puente g h
    exact (v _ _).mp (.unir (.vuelta (.hoja k (Or.inr rfl) ⟨0,Nat.zero_le _,origen g⟩))
      (.unir (.hoja k (Or.inr rfl) p)
       (.vuelta (.hoja j (Or.inr rfl) ⟨0,Nat.zero_le _,q⟩))))
  intro b x y
  refine ⟨fun a => ?_,expandir⟩
  let f := fun x : Nat => if p : 0<x then Classical.choose (hay p) else 1
  have q : Selector f := by
    intro x h
    unfold f
    rw [dif_pos h]
    exact Classical.choose_spec (hay h)
  have z := (RedGiroY.equivalencia q).mp a
  clear a
  induction z with
  | izquierda h p => exact .izquierda h p
  | inicial h p => exact .inicial h p
  | completa h r p => exact .completa h (fun v => r (u _ v h)) p
  | @puente e c n m h g r s k =>
    have t : Recorte L H D (marca c n) (81*m+20) := by
      by_cases d : D n
      · exact b n e c m d h g r s k
      obtain ⟨l,a,j⟩ := FechaGiroY.puente g s
      exact .unir (.vuelta (.inicial h (origen g)))
        (.unir (.completa h d a) (.vuelta (.inicial k j)))
    exact .unir t (.inicial k (q _ (by omega)))
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

end RecorteGiroY
#print axioms RecorteGiroY.expandir
#print axioms RecorteGiroY.criterio
