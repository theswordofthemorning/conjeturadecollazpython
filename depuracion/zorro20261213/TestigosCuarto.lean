/- Los umbrales del reloj se alcanzan en entradas concretas. -/
import UmbralCuarto
namespace TestigosCuarto
open Salidas RachaDerecha CuartoRacha DosTrasRacha

def Datos (k l s f j : Nat) :=
  let v := (81*k+21)/2^s
  let F := 3^s*v
  let A := 81*l+20
  0<k ∧ l<k ∧ 81*k+21=2^s*v ∧ v%2=1 ∧ F%16=f ∧
    iterar j A=iterar (s+4) (81*k+20) ∧
    iterar (j-1) A≠iterar (s+3) (81*k+20)
instance (k l s f j : Nat) : Decidable (Datos k l s f j) := by
  unfold Datos; dsimp only; infer_instance

theorem valida {k l s f j : Nat} (p : Datos k l s f j) :
    0<k ∧ (∃ F, Rama k s F ∧ F%16=f) ∧ Entrada k (81*l+20) s j := by
  obtain ⟨g,u,h,v,m,r,n⟩ := p
  exact ⟨g,⟨_,⟨_,h,v,rfl⟩,m⟩,Or.inr ⟨l,u,rfl⟩,r,fun _ => n⟩

set_option maxRecDepth 4096 in
theorem bordes :
    Datos 28 6 0 1 5 ∧
    Datos 6292 4419 0 9 13 ∧
    Datos 1924910 1424251 0 3 21 ∧
    Datos 414721 345211 1 9 19 ∧
    Datos 4576797 4515195 1 3 24 ∧
    Datos 8125055 6011771 2 9 23 ∧
    Datos 9613159 7112827 2 3 23 ∧
    Datos 40082443 29657211 4 9 25 ∧
    Datos 11237455 11086203 2 13 25 := by decide +kernel

#print axioms valida
#print axioms bordes
end TestigosCuarto
