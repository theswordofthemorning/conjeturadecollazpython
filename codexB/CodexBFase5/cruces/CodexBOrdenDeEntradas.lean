import CodexBCortesPorPadre

/- Codex B · En cualquier llegada común de 28 y 14 el origen
   largo es menor. El corto pertenece a uno de dos grupos. -/
namespace CodexBOrdenDeEntradas
open Salidas Reinicios CodexBArranque CodexBPadresAltos CodexBUltimoBrazo
open CodexBNudoDeV (En origen)
open CodexBCortesPorPadre CodexBCincoPuertas CodexBCuentaCatorce
open CodexBNudoCorto CodexBDosExcepciones
attribute [local irreducible] T iterar peso QuinceMenos.pendientes fuente
variable {r s m x y z w : ℕ}

theorem restos (p : En r x) : x%9=0 ∨ x%9=1 ∨ x%9=3 ∨ x%9=6 ∨ x%9=7 := by
  have := (rasgo (todas p.1)).2.1
  rwa [show x%9=r%9 by have := p.2;omega]

theorem ficha (p : En r x) : control r (4*iterar 16 x) := by
  have g := CodexBRestosDeEntrada.prefijo p
  unfold CodexBCortesPorPadre.control
  rw [show 4*iterar 16 x%243=4*iterar 16 r%243 by omega,
      show 4*iterar 16 x%729=4*iterar 16 r%729 by omega]
  exact CodexBCortesPorPadre.datos p.1

theorem peso_breve (a : Cita m s 14 y z) :
    (iterar 2 y%4096=puerta s → peso 16 m=11) ∧ peso 16 m=peso 14 m+1 := by
  have d := CodexBRestosDeEntrada.sube a.1.1 (CodexBIntermedioNecesario.necesario a)
  have h := of_decide_eq_true (List.all_eq_true.mp cortas _ d)
  refine ⟨fun g=>h.1 ?_,h.2⟩
  have f : y=m+2^2*(4096*(36*(y/589824))) := by
    have t := origen a.1;rw [P] at t;omega
  rw [f,(alzar _ _ _).1,mul_left_comm (3^_) 4096,Nat.add_mul_mod_self_left] at g
  rw [g,puerta];split_ifs <;> decide

theorem doce (p : En r x) (h : 12≤peso 16 r) :
    531441*(x+1)≤65536*(iterar 16 x+1) := by
  have e : 12≤peso 16 x := by rw [origen p,traslada _ le_rfl];exact h
  exact (Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_right (by decide) e)).trans
    (CodexBDesfaseDiez.inferior 16 x)

set_option maxHeartbeats 900000 in
theorem orden (p : Nudo r s x z) (a : Cita m s 14 y z) :
    x<y ∧ 1≤unidades (y%589824) := by
  rw [a.1.2]
  rcases CodexBPuertasCompatibles.puertas p a with h|⟨h,e⟩
  · have g := CodexBDosLecturas.ordinaria p a h
    have l := CodexBCincoUnidades.once p.1
    rw [V] at g
    rw [CodexBCortesPorPadre.once a.1.1 ((peso_breve a).1 h)];omega
  have g := CodexBDosLecturas.otra p a h e
  rw [V] at g
  have w : 4*iterar 16 x%243∈([23,50,104,185,212] : List ℕ) := by
    rw [show 4*iterar 16 x%243=27*(y%9)+23 by omega]
    rcases restos a.1 with v|v|v|v|v <;> rw [v] <;> decide
  obtain ⟨i,j⟩ := (ficha p.1).1 w
  have b : corto m := by unfold corto;have := a.1.2;omega
  have l := doce p.1 i
  rw [CodexBCortesPorPadre.una a.1.1 b];omega

end CodexBOrdenDeEntradas
#print axioms CodexBOrdenDeEntradas.ficha
#print axioms CodexBOrdenDeEntradas.peso_breve
#print axioms CodexBOrdenDeEntradas.orden
