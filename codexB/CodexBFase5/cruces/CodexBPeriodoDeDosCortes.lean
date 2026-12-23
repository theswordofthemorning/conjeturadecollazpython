import CodexBCortesLigeros

/- Codex B · R176. En una trayectoria fija, períodos del entero
   y diferencias recurrentes entre fechas ligeras son lo mismo.
   Ni la definición de fecha ligera ni la de pareja comparan
   enteros de salida o etiquetas de los extremos. -/
namespace CodexBPeriodoDeDosCortes
open Salidas (iterar sumar)
open CodexBIndicioEnDosFechas (Ligera minima vuelve)
open CodexBCortesLigeros (indicio demora al_final)
open CodexBEntrada (Repite)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x i h H : ℕ}
set_option maxHeartbeats 1250000

def Juntas (x h : ℕ) := ∀ N, ∃ i, N < i ∧ Ligera x i ∧ Ligera x (i+h)
def Proximas (x H : ℕ) := ∀ N, ∃ i h, N < i ∧ 0<h ∧ h≤H ∧ Ligera x i ∧ Ligera x (i+h)

theorem acotada (p : 0<x) (t : Proximas x H) : Repite x := by
  obtain ⟨i,h,r,l,u,a,b⟩ := t (demora x H)
  exact vuelve p (by omega) l (indicio p u (by omega) a b)

theorem identifica (p : 0<x) (t : Proximas x H) :
    ∃ N, ∀ i h, N < i → Ligera x i → Ligera x (i+h) → iterar h x=x := by
  obtain ⟨N,f⟩ := al_final p (acotada p t)
  refine ⟨N,fun i h l a b=>?_⟩
  have k := (f _ (by omega : N < i+h)).mp b
  rwa [sumar,(f _ l).mp a] at k

theorem multiplo (e : iterar h x=x) (n : ℕ) : iterar (n*h) x=x := by
  induction n with
  | zero => rw [zero_mul,iterar]
  | succ n ih => rw [Nat.succ_mul,sumar,ih,e]

theorem juntas (l : 0<h) (e : iterar h x=x) : Juntas x h := by
  intro N
  let i := (N+11)*h
  have t : N+11 ≤ i := Nat.le_mul_of_pos_right _ l
  have v : iterar i x=x := multiplo e _
  exact ⟨i,by omega,minima (by omega) v,minima (by omega) (by rw [sumar,v,e])⟩

theorem exacto (p : 0<x) (l : 0<h) : Juntas x h ↔ iterar h x=x := by
  refine ⟨fun t=>?_,juntas l⟩
  have a : Proximas x h := by
    intro N
    obtain ⟨i,r,f⟩ := t N
    exact ⟨i,h,r,l,le_rfl,f⟩
  obtain ⟨N,b⟩ := identifica p a
  obtain ⟨i,u,f,g⟩ := t N
  exact b i h u f g

theorem acotados (p : 0<x) : Proximas x H ↔ ∃ h, 0<h ∧ h≤H ∧ iterar h x=x := by
  constructor
  · intro t
    obtain ⟨N,f⟩ := identifica p t
    obtain ⟨i,h,r,l,u,a,b⟩ := t N
    exact ⟨h,l,u,f i h r a b⟩
  rintro ⟨h,l,u,e⟩ N
  obtain ⟨i,r,v⟩ := juntas l e N
  exact ⟨i,h,r,l,u,v⟩

end CodexBPeriodoDeDosCortes
#print axioms CodexBPeriodoDeDosCortes.acotada
#print axioms CodexBPeriodoDeDosCortes.identifica
#print axioms CodexBPeriodoDeDosCortes.multiplo
#print axioms CodexBPeriodoDeDosCortes.juntas
#print axioms CodexBPeriodoDeDosCortes.exacto
#print axioms CodexBPeriodoDeDosCortes.acotados
