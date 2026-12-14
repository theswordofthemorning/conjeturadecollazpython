/- Un solo factor y una sola progresión, a cualquier altura positiva. -/
import TablaNucleo
import ElevarNucleo

namespace NucleoPositivo
open Salidas Copa

theorem de_escala (h : Escala 6) : Regla (3^7) := by
  intro n ho hu
  have he : Junta (729*n) (2187*n+1) := by
    refine ⟨1,1,?_⟩
    simp only [iterar,T]
    rw [if_neg (by omega),if_pos (by omega)]
    omega
  unfold Une
  rw [puro hu,puro (show (3^7*n+1)%3≠0 by omega)]
  exact TresUnos.trans (h n hu) he

theorem seis : CotaRama.Ley ↔ Escala 6 := by
  constructor
  · intro h n hu
    exact CotaRama.comun (h n (by omega)) (h _ (by omega))
  intro h
  exact concluir Tabla.descenso (de_escala h)

theorem siete {a : Nat} (ha : 1≤a) (hb : a≤7) : CotaRama.Ley ↔ DosRaices.Ley a := by
  constructor
  · intro h
    exact DosRaices.extender (DosRaices.unidad.mp h) ha
  intro h
  apply seis.mpr
  intro t ht
  exact SaltoTrece.vuelta (DosRaices.quitar h hb ht)

theorem fila {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔ Fila 6 p :=
  seis.trans (reducir_fila hp)

def Puente (p : Nat) := ∀ n, n%6=1 → Junta n (729*(3^p*n+1))

theorem con_ley {p : Nat} (hp : 1≤p) (h : DosRaices.Ley p) :
    CotaRama.Ley ↔ Puente p := by
  constructor
  · intro hl n hn
    exact CotaRama.comun (hl n (by omega)) (hl _ (by omega))
  intro hu
  apply (fila hp).mpr
  intro n hn
  exact TresUnos.trans (SaltoTrece.vuelta (h n (by omega))) (hu n hn)

theorem tres_y_una : CotaRama.Ley ↔ DosRaices.Preguntas ∧ Puente 49 := by
  constructor
  · intro h
    have hl := DosRaices.extender (DosRaices.unidad.mp h) (by decide : 1≤49)
    exact ⟨DosRaices.equivalencia.mp hl,(con_ley (by decide) hl).mp h⟩
  rintro ⟨h,hp⟩
  exact (con_ley (by decide) (DosRaices.equivalencia.mpr h)).mpr hp

#print axioms seis
#print axioms siete
#print axioms fila
#print axioms tres_y_una
end NucleoPositivo
