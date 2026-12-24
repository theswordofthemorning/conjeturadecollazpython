import CodexBUnaCopiaEnCadaFranja
import UniformeConos

/- Codex B · R296. Importar el recuento de antepasadas de
   la afirmación 1483. Se transportan TODOS los conos a cada
   banda y a cada resto, sin multiplicidad ni pérdida logarítmica. -/
namespace CodexBCopiaDeTodosLosConos
open Finset Classical
open CodexBUnaCopiaEnCadaFranja (Franja Cabe simultanea clase)
open IndiceOnce.Conos (Visita Cuenta Uno)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {M a m Y x y n C : ℕ}
set_option maxHeartbeats 1650000

noncomputable def indices (y n : ℕ) := (range n).filter fun i=>Visita (i+1) y
noncomputable def banda (M a m Y : ℕ) := (range (2*Y)).filter (Franja M a m Y)
noncomputable def grupo (M a m Y y : ℕ) := (banda M a m Y).filter fun z=>Identicos y z

def Reparte (M m C : ℕ) :=
  ∀ a<M, ∀ Y y, Cuenta y (Y/C) ≤ #(grupo M a m Y y)

theorem indices_cuenta (y n : ℕ) : #(indices y n)=Cuenta y n := by
  induction n with
  | zero => simp [indices,Cuenta]
  | succ n ih =>
    unfold indices at *
    rw [range_add_one,filter_insert,Cuenta,Uno]
    split
    · rw [card_insert_of_notMem (by simp),ih]
    rw [ih,add_zero]

theorem miembros (p : 0<m) : x∈banda M a m Y ↔ Franja M a m Y x := by
  rw [banda,mem_filter,mem_range]
  refine ⟨And.right,fun h=>⟨?_,h⟩⟩
  have t := h.2.2
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  exact t.trans_le (by rw [←mul_assoc];exact Nat.mul_le_mul_right Y (by omega))

theorem pertenece (h : x∈indices y n) : x+1≤n ∧ Identicos y (x+1) := by
  obtain ⟨t,i,e⟩ := mem_filter.mp h
  have m := QuinceMenos.adelante i (x+1)
  rw [e] at m
  exact ⟨mem_range.mp t,identicos_symm m⟩

theorem todos (c : 0<M) (p : 0<m) : ∃ C, 0<C ∧ Reparte M m C := by
  obtain ⟨C,K,N,r,t⟩ := simultanea c m
  refine ⟨C,r,?_⟩
  intro a l Y y
  obtain ⟨f,u,v⟩ := t _ l Y
  have w {i : ℕ} (g : i∈indices y (Y/C)) : Cabe C Y (i+1) := by
    have q := (Nat.le_div_iff_mul_le r).mp (pertenece g).1
    exact ⟨by omega,by rwa [mul_comm]⟩
  rw [←indices_cuenta]
  refine card_le_card_of_injOn (fun i=>f (i+1)) ?_ ?_
  · intro i b
    obtain ⟨d,e⟩ := v _ (w b)
    exact mem_filter.mpr ⟨(miembros p).mpr d,identicos_trans (pertenece b).2 (clase e)⟩
  intro i b j d h
  exact Nat.succ.inj (u (w b) (w d) h)

theorem abierto (r : Reparte M m C) (l : a<M) {F : ℕ → Prop}
    (h : ∀ z∈banda M a m Y, Identicos y z → F z) :
    Cuenta y (Y/C) ≤ #((banda M a m Y).filter F) := by
  apply (r a l Y y).trans
  apply card_le_card
  intro z t
  obtain ⟨e,p⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨e,h z e p⟩

end CodexBCopiaDeTodosLosConos
#print axioms CodexBCopiaDeTodosLosConos.indices_cuenta
#print axioms CodexBCopiaDeTodosLosConos.miembros
#print axioms CodexBCopiaDeTodosLosConos.pertenece
#print axioms CodexBCopiaDeTodosLosConos.todos
#print axioms CodexBCopiaDeTodosLosConos.abierto

