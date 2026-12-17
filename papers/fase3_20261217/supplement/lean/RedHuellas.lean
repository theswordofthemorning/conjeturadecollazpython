/- Incidencias lado-terminal. Los índices de paso pueden superar al actual.
   El único uso de la inducción es en el índice final, estrictamente menor. -/
import FechasTerminales
import NueveOrigenes
namespace RedHuellas
open Salidas Copa RaicesGrafo HuellaPrefijo TerminalesHuella InduccionAisladas
open FechasTerminales

inductive Red (L H : Nat) : Nat → Nat → Prop where
  | hoja {l x s : Nat} : l<L → Lado l x → Hojas H x s → Red L H x s
  | vuelta {x y : Nat} : Red L H x y → Red L H y x
  | unir {x y z : Nat} : Red L H x y → Red L H y z → Red L H x z

def BajaIndice (k L H x : Nat) :=
  ∃ l b, l<k ∧ Lado l b ∧ Red L H x b

theorem reunion {L H x y : Nat} (p : Red L H x y) : Junta x y := by
  induction p with
  | hoja _ _ h => exact misma (contiene h)
  | vuelta _ ih => exact SaltoTrece.vuelta ih
  | unir _ _ ih ij => exact TresUnos.trans ih ij

theorem descenso {k L H x : Nat} (p : BajaIndice k L H x)
    (antes : ∀ m, m<k → Ambos m) : Llega x := by
  obtain ⟨l,b,u,lado,r⟩ := p
  apply (mismo_fin (reunion r)).mpr
  rcases lado with rfl|rfl
  · exact (antes l u).1
  · exact (antes l u).2

theorem reduccion (L H : Nat → Nat) :
    (∀ k, Ambos k) ↔
    ∀ k x, Lado k x → ¬BajaIndice k (L k) (H k) x → Llega x := by
  constructor
  · rintro u k x (rfl|rfl) _
    · exact (u k).1
    · exact (u k).2
  intro h k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have lado : ∀ x, Lado k x → Llega x := by
      intro x u
      by_cases p : BajaIndice k (L k) (H k) x
      · exact descenso p ih
      exact h k x u p
    exact ⟨lado _ (Or.inl rfl),lado _ (Or.inr rfl)⟩

theorem positivoLado {k x : Nat} (p : Lado k x) : 0<x := by
  unfold Lado at p
  omega

theorem libre {k x : Nat} (p : Lado k x) (i : Nat) : iterar i x%3 ≠ 0 := by
  apply PredecesorSalida.distinto (k:=k+1)
  rcases p with p|p
  · exact Or.inl ⟨k,by omega,p⟩
  · exact Or.inr ⟨k,by omega,p⟩

theorem directo {L H k x : Nat} (p : Lado k x) (u : k<L) (t : Apoyada k H x) :
    BajaIndice k L H x := by
  obtain ⟨l,b,v,r,e⟩ := t
  obtain ⟨s,q,w⟩ := (equivalencia (positivoLado p) (positivoLado r)).mp e
  exact ⟨l,b,v,r,.unir (.hoja u p q) (.vuelta (.hoja (by omega : l<L) r w))⟩

def Dentro (L H x a : Nat) := ∀ s, Hoja a s → Red L H x s

theorem inicio {k L H x i : Nat} (u : k<L) (p : Lado k x) (t : i≤H) :
    Dentro L H x (iterar i x) :=
  fun _ h => .hoja u p ⟨i,t,h⟩

theorem pequeno {k L H x a : Nat} (u : k<L) (p : Dentro L H x a)
    (r : a%3≠0) (t : 2*a+1<9*k+2) : BajaIndice k L H x := by
  obtain ⟨b,h,w,y⟩ := HuellaPrefijo.anterior r
  have g : 0<a := by omega
  have j : Lado (b/9) b := Or.inl (by omega)
  have c : Cruce 0 a b := ⟨b,⟨0,Nat.le_refl _,h⟩,0,Nat.le_refl _,base _⟩
  obtain ⟨s,⟨i,l,v⟩,q⟩ := (equivalencia g (positivoLado j)).mp c
  have : i=0 := by omega
  subst i
  obtain ⟨n,f,d⟩ := q
  exact ⟨_,b,by omega,j,.unir (p s v) (.vuelta (.hoja (by omega : b/9<L) j ⟨n,by omega,d⟩))⟩

theorem avanzar {L H x a l b j : Nat} (p : Dentro L H x a) (g : 0<a)
    (w : a%2=1) (u : l<L) (z : Lado l b) (t : j≤H) (e : iterar j b=T a) :
    Dentro L H x (T a) := by
  obtain ⟨s,r⟩ := hay g
  have h : Hojas H b s := ⟨j,t,e.symm ▸ FechasTerminales.paso (impar w) r⟩
  have q : Red L H x b := .unir (p s r) (.vuelta (.hoja u z h))
  intro c d
  exact .unir q (.hoja u z ⟨j,t,e.symm ▸ d⟩)

#print axioms reunion
#print axioms descenso
#print axioms reduccion
#print axioms directo
#print axioms pequeno
#print axioms avanzar
end RedHuellas
