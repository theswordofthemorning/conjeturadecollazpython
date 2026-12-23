import CodexBFormulaDeCita
import CodexBLotesDeCita

/- Codex B · Uso de las tablas con un índice arbitrario. -/
namespace CodexBAccesoCita
open Salidas (T iterar)
open Reinicios (peso)
open CodexBResiduoTrazo CodexBEncuentroDieciseis CodexBComprobacionDeCita
open CodexBFormulaDeCita CodexBLotesDeCita CodexBLecturaDeCita CodexBArbolesDeCita
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y j r s p w u n k : ℕ}

theorem certificado (a : viajero x) : certifica (x%589824)=true :=
  List.all_eq_true.mp todos _ a

theorem disponible_x (a : viajero x) : disponible (x%9216)=true := by
  have t := certificado a
  rw [certifica,Bool.and_eq_true,admite,Nat.mod_mod_of_dvd _ (by decide : 1024∣589824)] at t
  have b := (CodexBArranque.rasgo (CodexBPadresAltos.todas a)).2.1
  rw [disponible,admite,Bool.and_eq_true,decide_eq_true_eq,
    Nat.mod_mod_of_dvd _ (by decide : 1024∣9216)]
  exact ⟨t.1,by omega⟩

theorem acierta (a : viajero x) (l : j≤10) (b : x%modulo j 2=r) :
    valida (lector j) j r=true := by
  have t := List.all_eq_true.mp lecturas (x%9216) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [leeBien,disponible_x a,Bool.not_true,Bool.false_or] at t
  have h := List.all_eq_true.mp t j (List.mem_range.mpr (by omega))
  have d : modulo j 2∣9216 := mul_dvd_mul (pow_dvd_pow 2 l) (dvd_refl (3^2:ℕ))
  rwa [Nat.mod_mod_of_dvd _ d,b] at h

theorem ley (l : j≤10) (p : viajero x) (q : viajero y) (b : x%modulo j 2=r)
    (f : y%589824=s) (e : iterar j x = iterar 16 y) :
    lee (lector j) (iterar 16 s) 12=some (r,peso j r) ∧
    x = inicial (iterar 16 s) j r (peso j r)+modulo j 2*3^(peso 16 s-peso j r)*(y/589824) := by
  have u := alto (s:=s) (by rw [←f];exact q)
  have a := CodexBTrazo.cota j r
  have d : peso j r≤peso 16 s := by omega
  refine ⟨acertada b l (acierta p l b) ?_,indice b f d e⟩
  rw [e]
  exact residuo f d

theorem orden (l : j≤10) (p : viajero x) (q : viajero y)
    (e : iterar j x = iterar 16 y) : y<x := by
  obtain ⟨a,b⟩ := ley l p q rfl rfl e
  obtain ⟨_,_,_,_,u,d⟩ := extrae (certificado q) l a rfl rfl
  have g := Nat.mul_le_mul_right (y/589824) d.le
  have h := Nat.mod_add_div y 589824
  omega

theorem entrada : baja x y ↔ viajero x ∧ viajero y ∧ ∃ j≤10, iterar j x = iterar 16 y := by
  rw [ventana]
  refine ⟨And.right,fun h=>⟨?_,h⟩⟩
  obtain ⟨p,q,j,l,e⟩ := h
  exact orden l p q e

end CodexBAccesoCita
#print axioms CodexBAccesoCita.ley
#print axioms CodexBAccesoCita.orden
#print axioms CodexBAccesoCita.entrada
