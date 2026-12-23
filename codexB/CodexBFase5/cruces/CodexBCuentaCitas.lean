import CodexBBiyectaCita

/- Codex B · Las tablas sólo cuentan viajeros, sin sus nombres ni
   sus pesos, para cada par de fechas. Periodo de la tabla de precio
   y tabla física después del primer bloque. -/
namespace CodexBCuentaCitas
open Finset Salidas Reinicios CodexBBiyectaCita CodexBTrasladaCita
attribute [local irreducible] T iterar peso
variable {x y z D i d n M : ℕ}

instance (x i d y : ℕ) : Decidable (Gana x i d y) := by
  unfold Gana CodexBPrecioTecho.Mejora
  infer_instance
instance (x i d y : ℕ) : Decidable (Chico x i d y) := by unfold Chico;infer_instance

def antes (x i d : ℕ) := (range (x+2^i)).filter (Gana x i d)
def despues (x i d : ℕ) := (range x).filter (Chico x i d)
def Periodo (D M : ℕ) := ∀ x, 0<x → ∀ i≤D, ∀ d≤D, #(antes x i d)=#(antes (x+M) i d)
def Traduce (D M : ℕ) := ∀ x, 0<x → ∀ i≤D, ∀ d≤D, #(antes x i d)=#(despues (x+M) i d)

theorem mem_antes : y∈antes x i d ↔ Gana x i d y := by
  rw [antes,mem_filter,mem_range]
  exact and_iff_right_of_imp (fun g=>inicial g.2.1 (by
    have := g.2.2;unfold CodexBPrecioTecho.Mejora at this;omega))

theorem mem_despues : y∈despues x i d ↔ Chico x i d y := by
  rw [despues,mem_filter,mem_range]
  exact and_iff_right_of_imp (fun g=>g.2.1)

theorem cuenta (a : 0<x) (l : i≤D) (h : d≤D) (p : 0<n) :
    #(antes x i d)=#(despues (x+6^D*n) i d) := by
  apply Finset.card_bij (fun y _=>mueve x i D d y n)
  · exact fun _ r=>mem_despues.mpr (levanta l h p (mem_antes.mp r))
  · exact fun _ _ _ _=>inyectiva h
  intro v w
  obtain ⟨y,⟨t,g⟩,_⟩ := (exacta a l h p).mp (mem_despues.mp w)
  exact ⟨y,mem_antes.mpr t,g.symm⟩

theorem multiple (p : 0<n) : Traduce D (6^D*n) :=
  fun _ a _ l _ h=>cuenta a l h p

theorem seis (D n : ℕ) : Periodo D (6^D*n) := by
  intro x a i l d h
  have t := cuenta a l h (Nat.succ_pos n)
  have v := cuenta (x:=x+6^D*n) (by omega) l h (by decide : 0<1)
  rw [Nat.succ_eq_add_one,mul_add,mul_one,←add_assoc] at t
  rw [mul_one] at v
  exact t.trans v.symm

theorem periodo (g : Traduce D M) : Periodo D M := by
  intro x a i l d h
  have b := seis D 1 x a i l d h
  have e := g (x+6^D*1) (by omega) i l d h
  rw [add_right_comm] at e
  exact (b.trans e).trans (cuenta (x:=x+M) (by omega) l h (by decide : 0<1)).symm

theorem escala (g : Periodo D M) (n : ℕ) : Periodo D (M*n) := by
  induction n with
  | zero => intro x _ i _ d _;simp
  | succ n ih =>
    intro x a i l d h
    rw [mul_add,mul_one,←add_assoc]
    exact (ih x a i l d h).trans (g _ (by omega) i l d h)

theorem reduce (p : 1<y) (a : 0<M) (g : Periodo (D+1) M) (h : ¬y^(D+1)∣M) :
    ∃ u, 0<u ∧ ¬y∣u ∧ Periodo (D+1) (y^D*u) := by
  obtain ⟨k,u,b,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd a.ne' y (by omega)
  have l : k≤D := by
    by_contra! r
    exact h (by rw [e];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow y (by omega)) _)
  have t := escala g (y^(D-k))
  rw [e,mul_right_comm,←pow_add,Nat.add_sub_of_le l] at t
  exact ⟨u,Nat.pos_of_ne_zero (fun s=>b (by rw [s];exact dvd_zero _)),b,t⟩

end CodexBCuentaCitas
#print axioms CodexBCuentaCitas.cuenta
#print axioms CodexBCuentaCitas.seis
#print axioms CodexBCuentaCitas.periodo
#print axioms CodexBCuentaCitas.escala
#print axioms CodexBCuentaCitas.reduce
