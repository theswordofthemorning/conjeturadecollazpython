import CodexBDesfaseFranja
import CodexBMitades

/- Codex B · Cruce entre la exclusión a radio fijo y el encuentro en
   un radio variable. Ambas propiedades se imponen al mismo impar. -/
namespace CodexBVentanaMitad
open Salidas CodexBBalanceDoble CodexBSincronia CodexBDesfaseFranja
open CodexBCasillasMitad CodexBMitades CodexBSumaMitad CodexBBandaPeso
open CodexBFaseRaiz
variable {x y R n M L : ℕ}

def Fila (M L n : ℕ) := ∃ t>0, ∀ i≤L, ∀ r<M, Socio (2*n+1) 1 (r+M*(t+i))

theorem falta : Raro Falta := by
  unfold Raro
  apply Summable.congr finita
  intro n
  by_cases h : Falta n <;> simp only [CodexBPuentesV.coste,carga,h,ite_true,ite_false]

theorem fila (p : 0<M) (L : ℕ) : Raro (fun n=>¬Fila M L n) := by
  obtain ⟨B,_,t⟩ := entrega p L
  apply CodexBImparEntreDos.quita (max B 4) (falta.restringe (by decide : 0<2) 1)
  intro i v u
  by_contra q
  exact u (t (2*i+1) (by omega) q 1 (nivel_alto 1 (by omega)))

theorem sincroniza (p : Socio x 1 y) (h : 4≤x) :
    Coinciden x (2*y) := by
  have t : 1≤nivel x := nivel_alto 1 h
  have d : 1≤D (nivel x) := by unfold D;omega
  have q := p.1.1
  refine ⟨D (nivel x),?_⟩
  have v := show iterar (D (nivel x)-1+1) (2*y)=iterar (D (nivel x)) x by
    rw [iterar,show T (2*y)=y by unfold T;split <;> omega]
    exact q
  rwa [Nat.sub_add_cancel d,eq_comm] at v

theorem creciente : Raro (fun n=>SinSocio (ancho (2*n+1)) n) := by
  apply CodexBImparEntreDos.quita 2 (fila (by decide : 0<1) 0)
  intro i l g
  rintro ⟨t,_,u⟩
  have p : Socio (2*i+1) 1 t := by simpa using u 0 le_rfl 0 (by decide)
  have h := distancia p (by omega)
  rw [pow_one] at h
  exact g t (by omega) (by omega) (sincroniza p (by omega))

theorem simultanea (R : ℕ) (p : 0<M) (L : ℕ) :
    ¬Raro (fun n=>Desfase R n ∧ 2≤n ∧ Fila M L n) := by
  intro h
  apply inevitable R
  apply CodexBImparEntreDos.quita 2 (h.union (fila p L))
  intro i v t
  exact or_iff_not_imp_right.mpr (fun g=>⟨t,v,not_not.mp g⟩)

theorem distancia_real (h : Desfase R n) (p : 2≤n) (s : Socio (2*n+1) 1 y) :
    (n+R<y ∨ y+R<n) ∧ y≤n+ancho (2*n+1) ∧ n≤y+ancho (2*n+1) ∧
    fase y≠fase n ∧ Coinciden (2*n+1) (2*y) := by
  have e := sincroniza s (by omega)
  have f := reloj e
  rw [alterna.1] at f
  have g := distancia s (by omega)
  rw [pow_one] at g
  refine ⟨?_,by omega,by omega,fun d=>h.2 (f.trans (congrArg Neg.neg d)),e⟩
  by_contra! v
  exact separa h y v.1 v.2 e

end CodexBVentanaMitad
#print axioms CodexBVentanaMitad.fila
#print axioms CodexBVentanaMitad.sincroniza
#print axioms CodexBVentanaMitad.creciente
#print axioms CodexBVentanaMitad.simultanea
#print axioms CodexBVentanaMitad.distancia_real
