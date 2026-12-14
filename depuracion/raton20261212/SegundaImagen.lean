/- R² de todos los naturales, incluido cero, forma una familia suficiente. -/
import TablaVeintisiete
import PuentesSalida

namespace Segunda
open Copa SieteRelojes Banda CotaRama

def Q (k : Nat) := 81*k+20

theorem imagen (k : Nat) : destino k 2=Q k := by
  have := escala k 2
  unfold Q
  omega

theorem enP (k : Nat) : Q k=P (3*k) := by unfold Q P; omega

theorem permanece (k i : Nat) : destino (Q k) i=Q (destino k i) := by
  rw [←imagen,←imagen,concatenar,concatenar,Nat.add_comm]

theorem criterio : Ley ↔ ∀ k, Acierto (Q k) := by
  unfold Ley
  rw [Multiplo.equivalencia (by decide : 27%2=1) Multiplo.Tabla27.descenso]
  constructor
  · intro h k
    exact h _ (by unfold Q; omega) (by unfold Q; omega)
  intro h x _ hx
  have he : Q (x/81)=x := by unfold Q; omega
  exact he ▸ h (x/81)

theorem segunda : Ley ↔ ∀ k, Acierto (destino k 2) := by
  simp only [imagen,criterio]

theorem por_rama : Ley ↔ ∀ k, Rama (Q k) := by
  constructor
  · intro h k
    rw [enP]
    exact CotaRama.equivalencia.mp h _
  intro h
  exact criterio.mpr fun k => ⟨1,by decide,by decide,primero (h k)⟩

theorem exponentes {G : Nat} (hg : 1≤G) : Ley ↔
    ∀ k, ∃ g, 1≤g ∧ g≤G ∧ CotaRama.Une g (81*(4*k+1)) := by
  constructor
  · intro h k
    refine ⟨1,by decide,hg,?_⟩
    rw [show 81*(4*k+1)=V (3*k) by unfold V; omega]
    exact directo h _ _
  intro h
  apply por_rama.mpr
  intro k
  refine ⟨G, hg, ?_⟩
  intro i _
  obtain ⟨g,hg1,hg2,he⟩ := h (destino k i)
  rw [show 81*(4*destino k i+1)=4*Q (destino k i)+1 by unfold Q; omega,
      reducir,←permanece,concatenar] at he
  exact ⟨(g+1)/2,by omega,by omega,he⟩

#print axioms criterio
#print axioms segunda
#print axioms por_rama
#print axioms exponentes
end Segunda
