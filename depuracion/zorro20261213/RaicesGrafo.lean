/- Un componente que aún no llega a la base contiene un índice mínimo.
   Sus dos prefijos tienen que evitar todas las consultas anteriores. -/
import GrafoAnteriores
namespace RaicesGrafo
open Salidas GrafoAnteriores

def Lado (l a : Nat) := a=9*l+2 ∨ a=81*l+20

def Contacto (H l a : Nat) := ∃ m b i j, m<l ∧ Lado m b ∧ i≤H ∧ j≤H ∧
    iterar i a=iterar j b

theorem minimo {P : Nat → Prop} {l : Nat} (p : P l) : ∃ m, m≤l ∧ P m ∧ ∀ n, n<m → ¬P n := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases q : ∃ m, m<l ∧ P m
    · obtain ⟨m,h,f⟩ := q
      obtain ⟨n,g,t,u⟩ := ih m h f
      exact ⟨n,by omega,t,u⟩
    · exact ⟨l,Nat.le_refl _,p,fun n h f => q ⟨n,h,f⟩⟩

theorem raiz {k H a : Nat} (p : Lado k a) (q : Contacto H k a)
    (f : ¬BajoEnRed k H a) :
    ∃ l, l<k ∧ k≤12*l+3 ∧ ∀ b, Lado l b → Conecta k H a b ∧ ¬Contacto H l b ∧
      ∀ i, i≤H → 9*k+2<12*(iterar i b+1) := by
  obtain ⟨m,b,i,j,h,t,u,v,e⟩ := q
  have r := Conecta.tramo (Nat.le_refl k) u p
  rw [e] at r
  have s := r.sumar (Conecta.tramo (Nat.le_of_lt h) v t).invertir
  let P (z : Nat) := ∃ x, Lado z x ∧ Conecta k H a x
  obtain ⟨l,g,⟨c,y,z⟩,w⟩ := minimo (P:=P) (l:=m) ⟨b,t,s⟩
  have h1 : l<k := by omega
  have ambos : Conecta k H a (9*l+2) ∧ Conecta k H a (81*l+20) := by
    rcases y with rfl|rfl
    · exact ⟨z,z.sumar (Conecta.previo h1)⟩
    · exact ⟨z.sumar (Conecta.previo h1).invertir,z⟩
  have menor : k≤12*l+3 := by
    by_cases d : k≤12*l+3
    · exact d
    · exact False.elim (f ⟨_,ambos.1,by omega,by omega⟩)
  refine ⟨l,h1,menor,?_⟩
  intro B hb
  have d : Conecta k H a B := by rcases hb with rfl|rfl; exact ambos.1; exact ambos.2
  refine ⟨d,?_,?_⟩
  · rintro ⟨n,o,I,J,bn,rn,rI,rJ,eq⟩
    have v1 := d.sumar (Conecta.tramo (Nat.le_of_lt h1) rI hb)
    rw [eq] at v1
    exact w n bn ⟨o,rn,v1.sumar (Conecta.tramo (by omega : n≤k) rJ rn).invertir⟩
  intro I tI
  have pos : 0<iterar I B := by
    have a0 : 0<B := by rcases hb with rfl|rfl <;> omega
    clear tI
    induction I with
    | zero => exact a0
    | succ I ih =>
      rw [sumar I 1]
      change 0<T (iterar I B)
      unfold T; split <;> omega
  by_cases m0 : 12*(iterar I B+1)≤9*k+2
  · exact False.elim (f ⟨_,d.sumar (Conecta.tramo (Nat.le_of_lt h1) tI hb),pos,m0⟩)
  · omega

#print axioms raiz
end RaicesGrafo
