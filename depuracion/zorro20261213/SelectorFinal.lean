/- Elección P,D,V,R para el otro extremo. Al avanzar T nunca
   retrocede respecto de la accesibilidad por prefijo y bajadas. -/
import IntervaloVisitas
namespace SelectorFinal
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal InversaHuellas
open TrasladoBajadas
open Classical
variable {a b x s t n m i j F : Nat}

def Vertical (a : Nat) := ∃ F, FinImpar a F ∧ F%4=1

noncomputable def ult (a : Nat) : Nat :=
  if a≤1 then a
  else if a%2=0 then ult (a/2)
  else if a%4=1 then ult ((3*a+1)/4)
  else if Vertical a then ult (a/2)
  else if a%3=2 then ult ((2*a-1)/3)
  else a
termination_by a
decreasing_by all_goals omega

theorem par (v : a%2=0) : ult a=ult (a/2) := by
  by_cases g : a≤1
  · rw [show a/2=a by omega]
  rw [ult,if_neg g,if_pos v]

theorem doble (v : a%4=1) : ult a=ult ((3*a+1)/4) := by
  by_cases g : a≤1
  · rw [show (3*a+1)/4=a by omega]
  rw [ult,if_neg g,if_neg (show a%2≠0 by omega),if_pos v]

theorem vertical (h : b%2=1) (v : Vertical (2*b+1)) : ult (2*b+1)=ult b := by
  rw [ult,if_neg (show ¬2*b+1≤1 by omega),if_neg (show (2*b+1)%2≠0 by omega),
    if_neg (show (2*b+1)%4≠1 by omega),if_pos v,show (2*b+1)/2=b by omega]

theorem hoja (g : 0<a) : Hoja a (ult a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have p : ∀ b, Baja a b → Hoja a (ult b) := by
      intro b w
      obtain ⟨v,h,_⟩ := menor g w
      exact FechasTerminales.paso w (ih b h v)
    rw [ult]
    split
    · exact ⟨mismo _,fun _ v => by unfold Baja at v; omega⟩
    split
    · exact p _ (.inl ⟨by omega,rfl⟩)
    split
    · exact p _ (.inr (.inl ⟨by omega,by omega,by omega⟩))
    split
    · exact p _ (.inr (.inr (.inr ⟨by omega,by omega,rfl,by assumption⟩)))
    split
    · exact p _ (.inr (.inr (.inl ⟨by omega,by omega⟩)))
    refine ⟨mismo _,?_⟩
    intro b v
    rcases v with v|v|v|⟨_,_,_,u⟩ <;> first | omega | exact absurd u (by assumption : ¬Vertical a)

theorem positivoUlt (g : 0<a) : 0<ult a :=
  (cota g (Classical.choose_spec (hoja g).1)).1

theorem fija (g : 0<a) (h : Terminal a) : ult a=a := by
  obtain ⟨⟨_,q⟩,_⟩ := hoja g
  generalize ult a=z at q ⊢
  cases q with
  | fin => rfl
  | paso v _ => exact False.elim (h _ v)

theorem retrocede (h : a%4=3) (v : ¬Vertical a) : ∃ i, iterar i (ult a)=a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [ult,if_neg (show ¬a≤1 by omega),if_neg (show a%2≠0 by omega),
      if_neg (show a%4≠1 by omega),if_neg v]
    split
    · let b := (2*a-1)/3
      have e : 3*b+1=2*a := by unfold b; omega
      have y : ¬Vertical b := by
        rintro ⟨F,f,t⟩
        have z := finSiguiente (by omega : b%2=1) f
        rw [Salidas.paso (x:=b) a (by omega)] at z
        exact v ⟨_,z,t⟩
      obtain ⟨i,q⟩ := ih b (by omega) (by omega) y
      refine ⟨i+1,?_⟩
      rw [sumar i 1,q]
      exact Salidas.paso _ (by omega)
    exact ⟨0,rfl⟩

theorem verticalPar (h : b%4=2) : ult (2*b+1)=ult (T (T b)) := by
  have e : T b=b/2 := Salidas.paso _ (by omega)
  have q : T (b/2)=(3*b+2)/4 := Salidas.paso _ (by omega)
  rw [doble (by omega : (2*b+1)%4=1),par (by omega : (3*(2*b+1)+1)/4%2=0),
    e,q,show (3*(2*b+1)+1)/4/2=(3*b+2)/4 by omega]

end SelectorFinal
#print axioms SelectorFinal.hoja
#print axioms SelectorFinal.retrocede
#print axioms SelectorFinal.verticalPar
