import CodexBEntradaPorCapa
import CodexBDieciochoImpares

/- Codex B · Todas las entradas se cuentan por las fechas propias.
   Hay por lo menos una por cada impar anterior a la última marca. -/
namespace CodexBGradoDeLaSalida
open Salidas (T iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande distancia en)
open CodexBVisitaElegida (Cubierto)
open CodexBUnaSalida
open CodexBEntradaPorCapa
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x w y i j n : ℕ}
set_option maxHeartbeats 1050000

theorem seis (p : viajero w) : 6≤corte w := by
  by_contra! l
  obtain ⟨q,u,_,e⟩ := enlaza p
  rcases lt_trichotomy (sigue w) w with a|a|a
  · have := (distancia p q a (by omega : corte w≤16) e.symm).1
    omega
  · have t := (CodexBFugaEnLaRed.fijo p).mp a
    rw [t,CodexBSumidero159.fechas.1] at l
    omega
  have := (distancia q p a (by omega : cita w≤16) e).1
  omega

def fechas (w : ℕ) := {j | ∃ y, Lateral w j y}
def previos (w : ℕ) := {v | Llega w v}
noncomputable def grado (w : ℕ) := (previos w).ncard

theorem limita (w : ℕ) : fechas w ⊆ (↑(Finset.range (corte w)) : Set ℕ) := by
  rintro j ⟨y,h⟩
  exact Finset.mem_range.mpr h.1

theorem finitas (w : ℕ) : (fechas w).Finite :=
  (Finset.finite_toSet _).subset (limita w)

theorem finitos (w : ℕ) : (previos w).Finite :=
  Set.Finite.of_injOn (cabe w).mapsTo (cabe w).injOn (finitas w)

theorem cuenta (w : ℕ) : grado w=(fechas w).ncard := (cabe w).ncard_eq

theorem superior (w : ℕ) : grado w≤corte w := by
  rw [cuenta]
  have h := Set.ncard_le_ncard (limita w)
  rwa [Set.ncard_coe_finset,Finset.card_range] at h

theorem otra (a : i+1<corte w) (g : iterar i w%2=1) :
    Lateral w (i+1) (3*iterar i w+1) := by
  refine ⟨a,.inr (by omega),?_,?_⟩
  · rw [CodexBVisita.paso,T,T];split_ifs <;> omega
  intro _
  rw [Nat.add_sub_cancel];omega

def impares (w n : ℕ) :=
  (Finset.range n).filter (fun i=>iterar i w%2=1)

theorem suma (w n : ℕ) : (impares w n).card=peso n w := by
  induction n with
  | zero => simp [impares,peso]
  | succ n ih =>
    unfold impares at *
    rw [Cota.sumaPeso,Finset.range_add_one,Finset.filter_insert]
    have a : n∉(Finset.range n).filter (fun i=>iterar i w%2=1) := by simp
    rcases Nat.mod_two_eq_zero_or_one (iterar n w) with h|h
    · rw [ite_eq_right (by omega),ih,peso,h,peso];omega
    rw [ite_eq_left h,Finset.card_insert_of_notMem a,ih]
    simp [peso,h]

theorem inferior (p : n<corte w) : peso n w≤grado w := by
  have e : Nat.succ '' (↑(impares w n) : Set ℕ) ⊆ fechas w := by
    rintro _ ⟨i,t,rfl⟩
    obtain ⟨a,g⟩ := Finset.mem_filter.mp t
    have := Finset.mem_range.mp a
    exact ⟨_,otra (by omega : i+1<corte w) g⟩
  have h := Set.ncard_le_ncard e (finitas w)
  rw [Set.ncard_image_of_injective _ Nat.succ_injective,Set.ncard_coe_finset,suma] at h
  rw [cuenta];exact h

theorem limites (p : viajero w) : 4≤grado w ∧ grado w≤45 := by
  have h := CodexBDieciochoImpares.inicio (en p) (by decide : 0<5) (by decide)
  have v : 4≤peso 5 w := by
    by_contra! f
    have a := h.trans_le (Nat.pow_le_pow_right (by decide) (show peso 5 w≤3 by omega))
    exact absurd a (by decide)
  exact ⟨v.trans (inferior (seis p)),(superior w).trans (plazo w)⟩

end CodexBGradoDeLaSalida
#print axioms CodexBGradoDeLaSalida.seis
#print axioms CodexBGradoDeLaSalida.finitos
#print axioms CodexBGradoDeLaSalida.cuenta
#print axioms CodexBGradoDeLaSalida.superior
#print axioms CodexBGradoDeLaSalida.otra
#print axioms CodexBGradoDeLaSalida.suma
#print axioms CodexBGradoDeLaSalida.inferior
#print axioms CodexBGradoDeLaSalida.limites
