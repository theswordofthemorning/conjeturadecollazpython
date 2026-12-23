import CodexBNadieAntesDe16

/- Codex B · Para separar un par no hace falta que la regla incluya
   todas las fechas hasta la última permitida. Basta que ningún
   viajero esté autorizado a pasar más allá del corte. -/
namespace CodexBCorteConRegla
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBRedConRelevos (Regla grupo compara)
open CodexBCorteDeLaRed (ve)
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

def corte (L : Regla) (z : ℕ) := ∀ w, viajero w → ∀ i, L w i →
  ∀ j, iterar j w=z → i≤ j

variable {L : Regla} {x y z i j : ℕ}

theorem pasa (c : corte L z) (e : compara L x y) (p : ve z x) : ve z y := by
  obtain ⟨u,v,i,j,a,_,f⟩ := e
  obtain ⟨_,k,b⟩ := p
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (c _ u _ a _ b)
  exact ⟨v,j+d,(continua f d).symm.trans b⟩

theorem conserva (c : corte L z) (g : grupo L x y) : ve z x ↔ ve z y := by
  apply CodexBCorteDeLaRed.conserva _ g
  intro a b e
  obtain ⟨p,q,i,j,h,k,f⟩ := e
  exact ⟨pasa c ⟨p,q,i,j,h,k,f⟩,pasa c ⟨q,p,j,i,k,h,f.symm⟩⟩

end CodexBCorteConRegla
#print axioms CodexBCorteConRegla.conserva
