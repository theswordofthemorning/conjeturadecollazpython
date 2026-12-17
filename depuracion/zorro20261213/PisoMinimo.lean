/- El código elegido de cada hoja impone un límite inferior
   que se transmite a todos los valores de las bajadas. -/
import DescensoAnidado
namespace PisoMinimo
open Salidas VecinasPrefijo TerminalesHuella InduccionImpares IndiceTerminal RedHuellas
variable {v a b s L H i : Nat}

def Respeta (v a : Nat) := ∀ s, Hoja a s → ∃ l, Indice s l ∧ v≤2*l

theorem hereda (r : Respeta v a) (q : Ruta a b) : Respeta v b :=
  fun s p => r s ⟨unir q p.1,p.2⟩

theorem inicio (u : v/2<L) (p : ¬Menor v L H) (h : i≤H) :
    Respeta v (iterar i (origen v)) := by
  intro s w
  have a : 0<origen v := by unfold origen; split <;> omega
  have b := (cota (positivo a i) (Classical.choose_spec w.1)).1
  obtain ⟨k,t⟩ := IndiceTerminal.existe b w.2
  have r : k=0 ∨ Clases k := by
    by_cases e : s=1
    · have := t.2.2
      exact Or.inl (by omega)
    exact .inr ((dominio _).mp ⟨s,by omega,t⟩)
  refine ⟨k,t,Nat.le_of_not_gt ?_⟩
  intro e
  have d : codigo k<v := by unfold codigo; split <;> omega
  apply p
  refine ⟨codigo k,d,(clasificacion _).mpr ⟨k,r,rfl⟩,?_⟩
  have lado : ∀ w, RaicesGrafo.Lado (w/2) (origen w) := by
    intro w; unfold origen; split <;> simp [RaicesGrafo.Lado]
  exact .unir (.hoja u (lado v) ⟨i,h,w⟩)
    (.vuelta (.hoja (show codigo k/2<L by omega) (lado _)
      ⟨0,Nat.zero_le _,by rw [valor]; exact IndiceTerminal.contiene t⟩))

theorem piso (g : 0<a) (p : Respeta v a) : 3*v≤2*a := by
  obtain ⟨s,h⟩ := hay g
  obtain ⟨k,⟨_,_,u⟩,z⟩ := p s h
  have := RelojFuente.limite g h.1
  omega

theorem unoTres (g : 0<a) (p : Respeta v a) (c : a%3=1) : 3*v+1≤a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : Terminal a
    · obtain ⟨k,⟨_,_,u⟩,z⟩ := p a ⟨mismo _,h⟩
      omega
    obtain ⟨b,w⟩ := Classical.byContradiction (fun e : ¬∃ b, Baja a b =>
      h (fun b q => e ⟨b,q⟩))
    obtain ⟨o,l,_⟩ := menor g w
    have r := hereda p (uno w)
    have y := piso o r
    rcases w with w|w|w|w
    · omega
    · have := ih b l o r (by omega)
      omega
    · omega
    omega

theorem distinto (c : 0<v) (p : Respeta v a) (w : Hoja a s) : s≠1 := by
  obtain ⟨k,⟨_,_,u⟩,z⟩ := p s w
  omega

end PisoMinimo
#print axioms PisoMinimo.inicio
#print axioms PisoMinimo.piso
#print axioms PisoMinimo.unoTres
