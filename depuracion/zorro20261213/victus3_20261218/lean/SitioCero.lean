import Salidas

/-! Una identidad de SITIOS_DE_UNION.md, aplicada a los padres con resto
uno módulo nueve. La fórmula para el parámetro usa 65536 ≡ 7 mod 9. -/
namespace SitioCero
open Salidas

theorem seis (v : Nat) :
    0 < 7+64*v ∧ 7+64*v < 10+81*v ∧ iterar 6 (7+64*v) = 10+81*v := by
  refine ⟨by omega,by omega,?_⟩
  rw [iterar,paso (11+96*v) (by omega),iterar,paso (17+144*v) (by omega),
      iterar,paso (26+216*v) (by omega),iterar,paso (13+108*v) (by omega),
      iterar,paso (20+162*v) (by omega),iterar,paso (10+81*v) (by omega),iterar]

theorem trits (a t : Nat) (resto : a%9=1) :
    (a+589824*t)%81=10 ↔ t%9=(4+5*(a/9))%9 := by
  omega

theorem trasladar (a t : Nat) (resto : a%9=1) (p : t%9=(4+5*(a/9))%9) :
    ∃ m, 0<m ∧ m<a+589824*t ∧ iterar 6 m = a+589824*t := by
  have eq := (trits a t resto).2 p
  let v := (a+589824*t)/81
  have e : 10+81*v = a+589824*t := by unfold v; omega
  exact ⟨7+64*v,(seis v).1, by rw [← e]; exact (seis v).2.1, (seis v).2.2.trans e⟩

theorem piloto (u : Nat) :
    iterar 6 (2031943+4194304*u) = 212383+589824*(4+9*u) ∧
    0 < 2031943+4194304*u ∧ 2031943+4194304*u < 212383+589824*(4+9*u) := by
  have e := (seis (31749+65536*u)).2.2
  rw [show 7+64*(31749+65536*u) = 2031943+4194304*u by omega] at e
  exact ⟨by rw [e]; omega, by omega, by omega⟩

end SitioCero
#print axioms SitioCero.seis
#print axioms SitioCero.trits
#print axioms SitioCero.trasladar
#print axioms SitioCero.piloto
