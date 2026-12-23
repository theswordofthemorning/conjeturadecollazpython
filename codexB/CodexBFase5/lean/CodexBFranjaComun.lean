import CodexBRelojComun
import CodexBReencuentroV

/- Codex B · Todas las progresiones en una V por escala. Es una
   consecuencia necesaria para una fuga. Con los dos nombres fijos,
   la existencia de ventanas arbitrariamente altas también es suficiente. -/
namespace CodexBFranjaComun
open Salidas Reinicios CodexBArbolCima CodexBFranja CodexBUvesDisjuntas
open CodexBUveReal CodexBReencuentroV CodexBParejaFranja CodexBCapasV
open CodexBPesoComun CodexBRelojComun CodexBCima CodexBEntrada IgualdadIdentitaria
variable {b h P m v N x i j w : ℕ}

theorem marca (g : Precio P v) : Marca v (P-1) := by
  obtain ⟨j,a,_⟩ := g
  exact ⟨j,a.1.2.2.resolve_left a.2.1.ne',a.1.2.1⟩

theorem relojes (g : Llega b i x) (f : peso i x=w) :
    iterar i x=b+1 ∧ camino (i+w) x=b+1 := ⟨g.1,by rw [←f,atajo,g.1]⟩

def Completa (J K b h : ℕ) := ∃ i w, ∀ r, 0<r → r≤2^J*3^K → Ambas r J K b i w h

def Figura (J K N m v h : ℕ) := ∃ P, Uve N P ∧ Fisico P m ∧ Precio P v ∧
    Completa J K (P-1) h ∧ ∃ y, Sube y P ∧ Sube P (cima y) ∧ Ambos m v y

theorem conjunta (f : Par m v) (J K : ℕ) :
    ∃ B, 0<B ∧ ∀ N h, B*128^h≤N → Figura J K N m v h := by
  obtain ⟨D,g⟩ := simultanea f
  obtain ⟨A,p,t⟩ := residuos f.2.1.1 J K
  refine ⟨D+A,by omega,?_⟩
  intro N h l
  have q := (Nat.le_mul_of_pos_right _ (by positivity : 0<128^h)).trans l
  obtain ⟨P,y,s,a,z,c,d,e⟩ := g _ (by omega : D≤N)
  have n := ((Nat.mul_le_mul_right _ (Nat.le_add_left A D)).trans l).trans s.1
  exact ⟨P,s,a,z,t _ h (marca z) (by omega),y,c,d,e⟩

theorem exacta (J K h : ℕ) :
    Par m v ↔ ∀ B, ∃ N≥B, Figura J K N m v h := by
  constructor
  · intro f B
    obtain ⟨D,_,g⟩ := conjunta f J K
    exact ⟨B+D*128^h,by omega,g _ _ (by omega)⟩
  intro t
  refine CodexBUvesDisjuntas.muchas ?_
  intro B
  obtain ⟨N,l,P,s,u,v,_⟩ := t B
  exact ⟨N,l,P,s,u,v⟩

theorem sin_fuga (J K h : ℕ) (q : ∀ B, ∃ N≥B, ∀ P, Uve N P → ¬Completa J K (P-1) h)
    (a : 0<x) : Repite x := by
  by_contra! r
  obtain ⟨m,v,u,p,y,e,_⟩ := CodexBMarcasComunes.misma_clase a r
  obtain ⟨D,_,g⟩ := conjunta (show Par m v from ⟨p,e,identicos_trans (identicos_symm u) y⟩) J K
  obtain ⟨N,l,u⟩ := q (D*128^h)
  obtain ⟨P,s,_,_,t,_⟩ := g N h l
  exact u _ s t

end CodexBFranjaComun

#print axioms CodexBFranjaComun.relojes
#print axioms CodexBFranjaComun.conjunta
#print axioms CodexBFranjaComun.exacta
#print axioms CodexBFranjaComun.sin_fuga

