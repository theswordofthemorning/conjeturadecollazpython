import PadresCompletos

/-!
  Tabulación sobre la lista exacta de QuinceMenos. Ambos tests leen
  dieciséis pasos, con el mismo origen r. El segundo lleva una unidad
  de peso inicial en la rama 3r+2.
-/
namespace Baile
open QuinceMenos Reinicios Salidas Raices
set_option maxRecDepth 80000
set_option maxHeartbeats 0

def exterior (r : ℕ) : Bool :=
  iterar 16 r == iterar 16 (3*r+2) && peso 16 r == peso 16 (3*r+2)+1

theorem vecino16 : pendientes.all (fun r =>
    decide (iterar 16 (r-1) ≠ iterar 16 r)) = true := by decide +kernel

theorem fuera16 : (pendientes.filter exterior).length=6790 ∧
    pendientes.all (fun r => exterior r == decide (r%32768≠32767)) = true := by
  decide +kernel

theorem distinto {a : ℕ} (h : a∈padres) :
    iterar 16 (a-1) ≠ iterar 16 a := by
  rw [padres,List.mem_toFinset] at h
  exact of_decide_eq_true (List.all_eq_true.mp vecino16 a h)

theorem directo {a : ℕ} (h : a∈padres) (ha : a%32768 ≠ 32767) (x : ℕ) :
    iterar 16 (a+589824*x) = iterar 16 (3*(a+589824*x)+2) := by
  rw [padres,List.mem_toFinset] at h
  have he := List.all_eq_true.mp fuera16.2 a h
  simp [exterior,ha] at he
  rw [show 3*(a+589824*x)+2=3*a+2+2^16*(3*(9*x)) by ring,
    show 589824*x=2^16*(9*x) by ring,(alzar ..).1,(alzar ..).1,
    he.1,he.2,pow_succ,mul_assoc]

#print axioms vecino16
#print axioms fuera16
#print axioms distinto
#print axioms directo
end Baile
