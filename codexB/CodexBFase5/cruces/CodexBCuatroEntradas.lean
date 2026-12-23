import CodexBGradoEnNueve

/- Codex B · Se alcanza la cota inferior, en una subfamilia
   entera. La fase inicial de seis pasos necesita sólo los bits. -/
namespace CodexBCuatroEntradas
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBVisitaElegida (cero unico)
open CodexBEntradaDeTodos (propio)
open CodexBUnaSalida (corte dentro sigue punta)
open CodexBGradoDeLaSalida (grado seis)
open CodexBGradoEnNueve (exacta total)
variable {w i : ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def W (n : ℕ) := 6471+589824*(64*n)
def V (n : ℕ) := 8191+589824*(81*n)

theorem datos : viajero 6471 ∧ viajero 8191 ∧ iterar 6 6471=8191 ∧
    peso 6 6471=4 ∧ total 6471 6=4 := by
  unfold viajero
  decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem seis_entra (p : viajero w) (q : viajero (iterar 6 w)) :
    corte w=6 ∧ sigue w = iterar 6 w := by
  have h : corte w=6 := by
    have := seis p
    by_contra! e
    have u := (unico (dentro.mpr (by omega : 6<corte w)) (cero q)).2
    omega
  exact ⟨h,by rw [sigue,punta,h,propio q]⟩

theorem misma (n : ℕ) (l : i<6) : iterar i (W n)%9 = iterar i 6471%9 := by
  have e : W n=6471+2^i*(2^(6-i)*(589824*n)) := by
    rw [←mul_assoc (2^i),←pow_add,Nat.add_sub_of_le l.le,W]
    ring
  rw [e,(alzar _ _ _).1,show 3^peso i 6471*(2^(6-i)*(589824*n))=
    9*(3^peso i 6471*(2^(6-i)*(65536*n))) by ring,Nat.add_mul_mod_self_left]

theorem completo (n : ℕ) : viajero (W n) ∧ corte (W n)=6 ∧ sigue (W n)=V n ∧ grado (W n)=4 := by
  have p : viajero (W n) := by rw [viajero,W,Nat.add_mul_mod_self_left];exact datos.1
  have q : viajero (V n) := by rw [viajero,V,Nat.add_mul_mod_self_left];exact datos.2.1
  have e : iterar 6 (W n)=V n := by
    rw [show W n=6471+2^6*(589824*n) by unfold W;ring,(alzar _ _ _).1,
      datos.2.2.1,datos.2.2.2.1,V]
    ring
  obtain ⟨a,b⟩ := seis_entra p (e.symm ▸ q)
  refine ⟨p,a,b.trans e,?_⟩
  rw [exacta p,a,←datos.2.2.2.2,total,total]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have u : W n%3=6471%3 := by unfold W;omega
  rw [CodexBGradoEnNueve.prueba,CodexBGradoEnNueve.prueba,u,misma n (Finset.mem_range.mp hi)]

end CodexBCuatroEntradas
#print axioms CodexBCuatroEntradas.datos
#print axioms CodexBCuatroEntradas.seis_entra
#print axioms CodexBCuatroEntradas.completo
