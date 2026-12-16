/- Validez de las dos decisiones por componentes. El par actual no puede
   usarse como arista. El límite de los prefijos es local a cada extremo. -/
import Triangulo

namespace GrafoAnteriores
open Salidas Copa FalloMenor
open TresUnos (trans)
open SaltoTrece (vuelta)

inductive Conecta (k H : Nat) : Nat → Nat → Prop where
  | tramo {l i a : Nat} : l≤k → i≤H → (a=9*l+2 ∨ a=81*l+20) →
      Conecta k H a (iterar i a)
  | previo {l : Nat} : l<k → Conecta k H (9*l+2) (81*l+20)
  | invertir {a b : Nat} : Conecta k H a b → Conecta k H b a
  | sumar {a b c : Nat} : Conecta k H a b → Conecta k H b c → Conecta k H a c

theorem junta {k H a b : Nat} (h : Antes (9*k+2)) (c : Conecta k H a b) :
    Junta a b := by
  induction c with
  | @tramo l i a _ _ _ => exact Triangulo.camino i rfl
  | @previo l p => exact h l (by omega)
  | invertir _ ih => exact vuelta ih
  | sumar _ _ ih ij => exact trans ih ij

def BajoEnRed (k H a : Nat) :=
  ∃ z, Conecta k H a z ∧ 0<z ∧ 12*(z+1)≤9*k+2

theorem bajo {k H a : Nat} (h : Antes (9*k+2)) (c : BajoEnRed k H a) :
    Llega a := by
  obtain ⟨z,p,q,r⟩ := c
  exact (mismo_fin (junta h p)).mpr (base completa h z q r)

theorem paso {k H : Nat} (h : Antes (9*k+2))
    (c : Conecta k H (9*k+2) (81*k+20) ∨
      BajoEnRed k H (9*k+2) ∧ BajoEnRed k H (81*k+20)) : Bien k := by
  rcases c with unido|⟨p,q⟩
  · exact junta h unido
  obtain ⟨i,r⟩ := bajo h p
  obtain ⟨j,s⟩ := bajo h q
  exact ⟨i,j,r.trans s.symm⟩

#print axioms junta
#print axioms bajo
#print axioms paso
end GrafoAnteriores
