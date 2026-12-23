import CodexBArcos17
import CodexBArcos18
import CodexBPerfilReloj

/- Codex B · Extensión a los 589824 residuos, incluidos los 6800 padres.
   El plazo común se fija antes de elegir el destino. -/
namespace CodexBComunes18
open Salidas Reinicios CodexBResiduoTrazo CodexBRelojMixto
open CodexBRelojOptimo CodexBCubreReloj CodexBPerfilReloj
variable {d r w : ℕ}

theorem diecisiete : Universal 16 2 d 17 ↔ 774840994≤d := by
  exact exacto (J:=16) (K:=2) (d:=d)

theorem dieciocho (h : 238977≤d) : Universal 16 2 d 18 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 16≤d by omega)
  apply basta (J:=16) (K:=2) (d:=j) (w:=2) (by decide)
    (relaja CodexBArcos18.cubre le_rfl (by omega)) CodexBArcos17.cubre
  omega

theorem cualquiera (l : r<589824) (t : 238977≤d) (y : ℕ) (g : y%3≠0) :
    ∃ a, 0<r+589824*a ∧ iterar d (r+589824*a)=y ∧ peso d (r+589824*a)=18 := by
  obtain ⟨x,p,e,h⟩ := dieciocho t r l y g
  change x%589824=r at e
  exact ⟨x/589824,by rw [←e,Nat.mod_add_div];exact ⟨p,h⟩⟩

theorem necesario (h : Todos 16 2 r d 18) (l : r<589824) (g : peso 16 r=16) :
    Cubre 18 (d-16) 2 := by
  obtain ⟨x,_,_,t⟩ := h 1 (by decide)
  have v := CodexBTrazo.cota d x
  rw [t.2] at v
  have m := universal (by decide : 0<2) (J:=16) (K:=2) (r:=r) (d:=d-16) l
  rw [g,show 16+(d-16)=d by omega] at m
  exact m.mp h

end CodexBComunes18

#print axioms CodexBComunes18.diecisiete
#print axioms CodexBComunes18.dieciocho
#print axioms CodexBComunes18.cualquiera
#print axioms CodexBComunes18.necesario

