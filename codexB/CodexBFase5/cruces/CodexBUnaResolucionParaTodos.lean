import CodexBNivelQueDetieneLosCircuitos

/- Codex B · R231. La exclusión simultánea de circuitos
   expansivos recurrentes equivale a una cota común de
   las alturas finales. Comparación con la red de 45. -/
namespace CodexBUnaResolucionParaTodos
open Salidas (iterar sumar)
open CodexBTodasLasUniones (Sitio)
open CodexBPalabrasDeCincoLetras (tiempo cotas avanza)
open CodexBInduccionEnCincoLetras (positivo)
open CodexBRepresentantesFinitos (Finitas)
open CodexBReduccionPorVueltas (Memoria SinFugas)
open CodexBNivelQueDetieneLosCircuitos (Corta sin_fugas finitas)
open CodexBPesoDeUnaOrbitaAcotada (Acotada acota)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {B b : ℕ}
set_option maxHeartbeats 1300000

def Techo (M : ℕ) := ∀ x, 0<x → ∃ N, ∀ i, N ≤ i → iterar i x≤M

theorem primeras (r : SinFugas) (B : ℕ) :
    ∃ M, ∀ y, 0<y → y≤B → Acotada y M := by
  induction B with
  | zero => exact ⟨0,fun _ l h=>False.elim (by omega)⟩
  | succ B ih =>
    obtain ⟨K,u⟩ := ih
    obtain ⟨P,g⟩ := acota (r _ (Nat.succ_pos B))
    refine ⟨max K P,fun y p h i=>?_⟩
    rcases lt_or_eq_of_le h with l|e
    · exact (u _ p (Nat.le_of_lt_succ l) i).trans (le_max_left ..)
    rw [e]
    exact (g i).trans (le_max_right ..)

theorem techo (f : Finitas) (r : SinFugas) : ∃ M, Techo M := by
  obtain ⟨K,h⟩ := f
  obtain ⟨M,t⟩ := primeras r K
  refine ⟨M,fun x p=>?_⟩
  obtain ⟨y,q,g,v⟩ := h _ p
  obtain ⟨i,j,u⟩ := (CodexBIdentidad.shortcut ..).mp v
  refine ⟨i,fun k l=>?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [sumar,u,←sumar]
  exact t _ q g _

theorem corta (h : Techo B) (u : B≤9*2^b) : Corta b := by
  intro w p c
  obtain ⟨N,g⟩ := h _ (positivo p)
  obtain ⟨i,l,a⟩ := CodexBSiElCircuitoSeRealiza.supera p c N
  have t := g _ (l.trans (cotas w i).1)
  rw [avanza] at t
  exact a.not_ge (t.trans u)

theorem universal : (∃ b, Corta b) ↔ Finitas ∧ SinFugas := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨finitas h,sin_fugas.mpr (fun w p=>⟨b,h w p⟩)⟩
  rintro ⟨f,r⟩
  obtain ⟨M,g⟩ := techo f r
  exact ⟨M,corta g ((Nat.lt_pow_self (by decide : 1<2)).le.trans
    (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem final : (∃ b, Corta b) ↔ ∃ M, Techo M := by
  refine ⟨fun h=>techo (universal.mp h).1 (universal.mp h).2,?_⟩
  rintro ⟨M,g⟩
  exact ⟨M,corta g ((Nat.lt_pow_self (by decide : 1<2)).le.trans
    (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem cuarenta_y_cinco : (∃ b, Corta b) ↔ ∃ k, Memoria k := by
  rw [universal,CodexBReduccionPorVueltas.criterio]

end CodexBUnaResolucionParaTodos
#print axioms CodexBUnaResolucionParaTodos.primeras
#print axioms CodexBUnaResolucionParaTodos.techo
#print axioms CodexBUnaResolucionParaTodos.corta
#print axioms CodexBUnaResolucionParaTodos.universal
#print axioms CodexBUnaResolucionParaTodos.final
#print axioms CodexBUnaResolucionParaTodos.cuarenta_y_cinco

