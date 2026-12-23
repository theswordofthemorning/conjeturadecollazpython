import CodexBTresCabeceras
import CodexBDosLecturas

/- Codex B · Entrada de cualquiera de los dos tipos. Si la forma
   larga está entera y hay una lectura corta de la última V con un
   paso previo, éste ha de ser largo y fuerzan tres cabeceras. -/
namespace CodexBPrevioDeV
open Salidas Reinicios CodexBArranque CodexBRestosDeEntrada CodexBTresCabeceras
open CodexBDosExcepciones CodexBNudoCorto CodexBUltimoBrazo CodexBTextoDeUves
open CodexBLecturaUnica Pieza
open CodexBNudoDeV (En)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes catorce veintiocho
variable {r s m x y z w t v : ℕ} {d : Pieza}

def previo (x : ℕ) := ∃ d w, enlace d w x

theorem resto (p : previo y) : V y%19683∈catorce ∨ V y%6561∈veintiocho := by
  obtain ⟨d,w,h⟩ := p
  cases d with
  | una r s => exact Or.inl (corto h)
  | dos r s => exact Or.inr (CodexBRestosDeEntrada.largo h)

theorem ficha (p : En r x) : control r (4*iterar 16 r) :=
  of_decide_eq_true (List.all_eq_true.mp comprueba _ p.1)

theorem proyeccion (p : previo y) : (3*V y+2)%2187∈ambas := by
  rcases resto p with a|a
  · rw [show (3*V y+2)%2187=(3*(V y%19683)+2)%2187 by omega]
    exact of_decide_eq_true (List.all_eq_true.mp proy _ (List.mem_append_left _ a))
  rw [show (3*V y+2)%2187=(3*(V y%6561)+2)%2187 by omega]
  exact of_decide_eq_true (List.all_eq_true.mp proy _ (List.mem_append_right _ a))

theorem primera (p : En r x) (g : previo y) (h : 4*iterar 16 x=3*V y+2) :
    iterar 14 x=V y := by
  have e := prefijo p
  have a := proyeccion g
  rw [show (3*V y+2)%2187=(4*iterar 16 r)%2187 by omega] at a
  have m := (ficha p).1 a
  have u : x=r+2^14*(4*(9*(x/589824))) := by
    have f := CodexBNudoDeV.origen p;rw [P] at f;omega
  exact CodexBDosLecturas.con_par
    (by rw [u,(alzar _ _ _).1,mul_left_comm (3^_) 4,Nat.add_mul_mod_self_left,m]) h

theorem segunda (p : Nudo r s x z) (e : entera (dos r s)) (h : Cita m s 14 y z)
    (a : previo y) : 4*iterar 16 x=9*V y+14 := by
  rcases CodexBDosLecturas.dos p h with u|u
  · exact (imposible e p (show Cita r m 14 x y from ⟨p.1,h.1,primera p.1 a u⟩)).elim
  exact u

theorem corta_imposible (p : En r x) (h : 4*iterar 16 x=9*V y+14)
    (a : Cita t m 14 w y) : False := by
  have e := prefijo p
  have f := corto a
  apply (ficha p).2.1
  rw [show (4*iterar 16 r)%19683=(9*(V y%19683)+14)%19683 by omega]
  exact of_decide_eq_true (List.all_eq_true.mp proy14 _ f)

theorem tres (p : En r x) (h : 4*iterar 16 x=9*V y+14) (a : Nudo t m w y) :
    V y%6561=3178 ∧ (x%65536=5147 ∨ x%65536=28415 ∨ x%65536=31847) := by
  have e := prefijo p
  have f := CodexBRestosDeEntrada.largo a
  have b : (4*iterar 16 r)%59049∈solo28 := by
    rw [show (4*iterar 16 r)%59049=(9*(V y%6561)+14)%59049 by omega]
    exact of_decide_eq_true (List.all_eq_true.mp proy28 _ f)
  have g := (ficha p).2.2 b
  have k := p.2
  omega

end CodexBPrevioDeV
#print axioms CodexBPrevioDeV.primera
#print axioms CodexBPrevioDeV.segunda
#print axioms CodexBPrevioDeV.corta_imposible
#print axioms CodexBPrevioDeV.tres
