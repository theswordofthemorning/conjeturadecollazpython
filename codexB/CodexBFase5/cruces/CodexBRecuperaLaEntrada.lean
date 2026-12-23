import CodexBTreintaYNueve

/- Codex B · Se pueden recuperar las entradas y el período de
   cada padre conociendo sólo su secuencia de veredictos. -/
namespace CodexBRecuperaLaEntrada
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBRedDeOmar CodexBPrevioDeV
open CodexBCortesPorPadre CodexBPeriodoPorPadre CodexBPatronPropio
open CodexBNudoDeV (En dentro)
open CodexBDesplazaIndice (corrimiento)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s u d e t : ℕ}

theorem compone (h : Identicos r s d) (k : Identicos s u e) :
    Identicos r u (d+e) := by
  intro t
  rw [←add_assoc]
  exact (h _).trans (k _)

theorem inversa (p : Padre s) (h : Identicos r s d) : ∃ e, Identicos s r e := by
  have g : 0<periodo s := by rw [periodo];positivity
  let e := periodo s*d-d
  have j : periodo s∣e+d := ⟨d,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ g)⟩
  exact ⟨e,fun t=>(multiplo (suficiente p) j t).trans
    (by rw [←add_assoc];exact (h _).symm)⟩

theorem hereda (p : Identicos r s d) (v : Periodo s e) : Periodo r e := by
  intro t
  rw [p t,p (t+e),add_right_comm t e d]
  exact v _

theorem igual (p : Padre r) (q : Padre s) (h : Identicos r s d) :
    periodo r=periodo s := by
  obtain ⟨_,k⟩ := inversa q h
  exact Nat.dvd_antisymm ((CodexBPeriodoPropio.exacto p).mp (hereda h (suficiente q)))
    ((CodexBPeriodoPropio.exacto q).mp (hereda k (suficiente p)))

theorem conserva (p : Padre r) (t k : ℕ) :
    previo (P r t) ↔ previo (P r (t+3^23*k)) := by
  apply CodexBMismasEntradas.mismas (dentro p _) (dentro p _)
  apply CodexBDesplazaIndice.ternario (.inl rfl)
  rw [Nat.ModEq,mul_left_comm,Nat.add_mul_mod_self_left]

theorem reconoce (p : Padre r) (t : ℕ) :
    previo (P r t) ↔ ∀ k, ¬Minima (P r (t+3^23*k)) := by
  refine ⟨fun f k=>CodexBCuatroDescartes.aplica (.inl ((conserva p t k).mp f)),fun f=>?_⟩
  have u : Nat.Coprime (3^(2+peso 16 r)*3^23) 4 := by
    rw [←pow_add];exact Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 4)
  obtain ⟨k,a⟩ := corrimiento u (by decide) 0 (iterar 16 r+3^(2+peso 16 r)*t)
  have l : iterar 16 (P r (t+3^23*k))%4=0 := by
    have g : iterar 16 (P r (t+3^23*k))=iterar 16 r+3^(2+peso 16 r)*(t+3^23*k) :=
      (CodexBResiduoTrazo.avanza _ 16 2 _).1
    rw [g,mul_add,←add_assoc,←mul_assoc (3^_) (3^23)]
    exact a.symm
  by_contra w
  exact f k (CodexBCertificaMinimo.simple (CodexBDetenidaPorCuatro.termina l)
    (CodexBCertificaMinimo.base _ (mt (conserva p t k).mpr w)))

theorem entradas (p : Padre r) (q : Padre s) (h : Identicos r s d) (t : ℕ) :
    previo (P r t) ↔ previo (P s (t+d)) := by
  rw [reconoce p,reconoce q]
  exact forall_congr' fun k=>not_congr (by rw [h,add_right_comm])

end CodexBRecuperaLaEntrada
#print axioms CodexBRecuperaLaEntrada.inversa
#print axioms CodexBRecuperaLaEntrada.igual
#print axioms CodexBRecuperaLaEntrada.reconoce
#print axioms CodexBRecuperaLaEntrada.entradas
