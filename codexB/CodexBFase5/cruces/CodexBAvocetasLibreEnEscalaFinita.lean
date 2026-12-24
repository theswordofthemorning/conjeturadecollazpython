import CodexBAvocetasReducirLaFechaTemprana

/- Codex B · R706 · Avocetas. La unión sobre todos los exponentes y ambos relojes se decide con d más siete exponentes. Se conserva la escala combinada para el conteo. -/
namespace CodexBAvocetasLibreEnEscalaFinita
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (Libre V N)
open CodexBAvocetasDosBordes (Ventana libres)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasColumnasVisibles (Visible)
open CodexBAvocetasReducirLaFechaTemprana (paso Evento reduce salto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Alguna (d i : ℕ) := ∃ k, Libre d i k
def Anterior (d j u p q i : ℕ) := peso j (V i)≤u ∧ Evento j (d+5-j) u p q i

variable {d j i k u p q : ℕ}

theorem parte (l : i<2^d) (g : Libre d i k) :
    Ventana d i k ∨ ∃ j≤d, k<d+7 ∧
      ∃ u<d+7, Anterior d j u 2 3 i ∨ Anterior d j u 3 2 i := by
  rw [Libre,puntas] at g
  rcases g with ⟨j,b,e⟩|⟨j,b,e⟩
  · rcases le_or_gt j d with h|h
    · obtain ⟨t,v,r,z⟩ := reduce h l (by decide : 0<3) (by decide) e.symm
      exact Or.inr ⟨j,h,by omega,v,r,Or.inr z⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show d+1≤j by omega)
    rw [sumar,show d+5=d+1+4 by omega,sumar (d+1) 4] at e
    exact Or.inl ⟨t,by omega,4,le_rfl,e⟩
  rcases le_or_gt j d with h|h
  · obtain ⟨t,v,r,z⟩ := reduce h l (by decide : 0<2) (by decide) e.symm
    exact Or.inr ⟨j,h,by omega,v,r,Or.inl z⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show d+1≤j by omega)
  rw [sumar,show d+5=d+1+4 by omega,sumar (d+1) 4] at e
  exact Or.inl ⟨4,le_rfl,t,by omega,e.symm⟩

theorem basta (l : i<2^d) : Alguna d i ↔ ∃ k<d+7, Libre d i k := by
  constructor
  · rintro ⟨k,t⟩
    rcases parte l t with v|⟨_,_,h,_⟩
    · have h := (CodexBAvocetasColumnasVisibles.dos l).mpr ⟨k,v⟩
      rcases h with r|r
      · exact ⟨0,by omega,libres r⟩
      exact ⟨1,by omega,libres r⟩
    exact ⟨k,h,t⟩
  rintro ⟨k,_,t⟩
  exact ⟨k,t⟩

theorem concreta (a : j≤d) (b : Anterior d j u p q i) :
    ∃ k≤u, iterar (d+5) (N d i (p*3^k))=iterar j (N d i (q*3^k)) := by
  obtain ⟨l,f⟩ := b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨k,by omega,?_⟩
  rw [show d+5=j+(d+5-j) by omega,sumar,paso (by omega),paso (by omega)]
  rw [Evento,show salto (d+5-j) (peso j (V i)+k)=salto (d+5-j) (peso j (V i))*3^k by
    unfold salto;rw [pow_add];ring] at f
  exact f

theorem clasifica (l : i<2^d) : Alguna d i ↔ Visible d i ∨
    ∃ j≤d, ∃ u<d+7, Anterior d j u 2 3 i ∨ Anterior d j u 3 2 i := by
  constructor
  · rintro ⟨k,t⟩
    rcases parte l t with f|⟨j,r,_,v⟩
    · exact Or.inl ((CodexBAvocetasColumnasVisibles.dos l).mpr ⟨k,f⟩)
    exact Or.inr ⟨j,r,v⟩
  rintro (f|⟨j,r,u,_,h|h⟩)
  · obtain ⟨k,b⟩ := (CodexBAvocetasColumnasVisibles.dos l).mp f
    exact ⟨k,libres b⟩
  · obtain ⟨k,_,e⟩ := concreta r h
    exact ⟨k,d+5,le_rfl,j,by omega,e⟩
  obtain ⟨k,_,e⟩ := concreta r h
  exact ⟨k,j,by omega,d+5,le_rfl,e.symm⟩

end CodexBAvocetasLibreEnEscalaFinita
#print axioms CodexBAvocetasLibreEnEscalaFinita.parte
#print axioms CodexBAvocetasLibreEnEscalaFinita.basta
#print axioms CodexBAvocetasLibreEnEscalaFinita.concreta
#print axioms CodexBAvocetasLibreEnEscalaFinita.clasifica
