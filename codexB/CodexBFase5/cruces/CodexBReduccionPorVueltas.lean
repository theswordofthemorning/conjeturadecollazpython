import CodexBInventarioDeCiclos
import CodexBRepresentantesFinitos

/- Codex B · El criterio de Omar para pasar de los grupos que se
   repiten a una lista finita. Se aíslan sus dos condiciones.
   Ninguna de ellas se adopta como hipótesis permanente. -/
namespace CodexBReduccionPorVueltas
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBMapaRecurrente
open CodexBRedFuncional (mantiene exacta Reunion)
open CodexBEntradaDeTodos (proyecta propio destino)
open CodexBInventarioDeCiclos (lista finita cola)
open CodexBDosSalidasRecurrentes (equivalente)
open CodexBRepresentantesFinitos (positiva Finitas)
open CodexBEntrada (Repite)
open IgualdadIdentitaria (Identicos Collatz identicos_trans llega_a_1_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y b d K N V : ℕ}
set_option maxHeartbeats 1500000

def Memoria (b : ℕ) := ∀ w, viajero w → ¬Bifurca w b
def Acotada (K : ℕ) := ∀ w, viajero w → Cola w K
def SinFugas := ∀ x, 0<x → Repite x

theorem suficiente (h : Memoria b) : Acotada (techo b) :=
  fun _ p=>induccion p ((equivalente p).mpr (h _ p))

theorem alarga (h : Cola w K) (l : K≤V) : Cola w V := by
  obtain ⟨i,d,a,r,e⟩ := h
  exact ⟨i,d,a,r.trans l,e⟩

theorem memoria (h : Acotada K) : Memoria K :=
  fun _ p=>(equivalente p).mp (necesaria (alarga (h _ p) (Nat.le_succ _)))

theorem finitos (h : Acotada K) : Finitas := by
  obtain ⟨B,v⟩ := (finita K).bddAbove
  refine ⟨B,fun x p=>?_⟩
  obtain ⟨q,f⟩ := destino p
  obtain ⟨i,u⟩ := cola q (h _ q)
  exact ⟨_,positiva u.1,v u,identicos_trans f (mantiene q i).2⟩

theorem sin_fugas (h : Acotada K) : SinFugas := by
  intro x p
  obtain ⟨i,d,t,_,e⟩ := h _ (destino p).1
  exact (CodexBFugaEnLaRed.fiel p).mpr ⟨i,d,t,e⟩

theorem transporta (r : Reunion x y) (h : Cola y K) : Cola x K := by
  obtain ⟨u,v,g⟩ := r
  obtain ⟨i,d,t,b,e⟩ := h
  refine ⟨i+u,d,t,b,?_⟩
  rw [Function.iterate_add_apply,g,←Function.iterate_add_apply sigue i v]
  exact repite e (Nat.le_add_right _ _)

theorem hasta (h : SinFugas) (B : ℕ) : ∃ K, ∀ x, 0<x → x≤B → Cola (proyecta x) K := by
  induction B with
  | zero => exact ⟨0,fun _ p l=>by omega⟩
  | succ b ih =>
    obtain ⟨k,t⟩ := ih
    obtain ⟨i,d,l,g⟩ := (CodexBFugaEnLaRed.fiel (Nat.succ_pos b)).mp (h _ (Nat.succ_pos b))
    refine ⟨k+d,fun x p a=>?_⟩
    rcases lt_or_eq_of_le a with e|rfl
    · exact alarga (t x p (by omega)) (by omega)
    exact ⟨i,d,l,by omega,g⟩

theorem uniforme (h : SinFugas) (f : Finitas) : ∃ K, Acotada K := by
  obtain ⟨B,c⟩ := f
  obtain ⟨K,g⟩ := hasta h B
  refine ⟨K,fun w p=>?_⟩
  obtain ⟨y,q,e,t⟩ := c _ (positiva p)
  have r := (exacta (positiva p) q).mp t
  rw [propio p] at r
  exact transporta r (g _ q e)

theorem criterio : (∃ b, Memoria b) ↔ Finitas ∧ SinFugas := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨finitos (suficiente h),sin_fugas (suficiente h)⟩
  rintro ⟨f,h⟩
  obtain ⟨k,u⟩ := uniforme h f
  exact ⟨k,memoria u⟩

theorem decision (h : Acotada K) : Collatz ↔ ∀ x∈lista K, x=159 := by
  constructor
  · intro g x f
    obtain ⟨p,d,t,_,e⟩ := f
    exact CodexBFugaEnLaRed.unico p t e ((llega_a_1_iff _).mp (g _ (positiva p)))
  intro g
  apply CodexBSumidero159.collatz.mpr
  intro w p
  obtain ⟨i,e⟩ := cola p (h _ p)
  exact ⟨i,g _ e⟩

end CodexBReduccionPorVueltas
#print axioms CodexBReduccionPorVueltas.suficiente
#print axioms CodexBReduccionPorVueltas.memoria
#print axioms CodexBReduccionPorVueltas.finitos
#print axioms CodexBReduccionPorVueltas.sin_fugas
#print axioms CodexBReduccionPorVueltas.uniforme
#print axioms CodexBReduccionPorVueltas.criterio
#print axioms CodexBReduccionPorVueltas.decision
