import CodexBRazonDeLaEscala

/- Codex B · Dos ausencias en la lectura inversa dan una altura
   de corte. Existe siempre un corte logarítmico en el viajero. -/
namespace CodexBAlturaDeUnGrupo
open CodexBRutaAbierta CodexBSufijoDeCinco CodexBCuentaAmbosSentidos
open CodexBTextoDeUves (paso enlace)
open CodexBComponenteIlimitada (terminal positiva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z h k n m : ℕ}

def tope (h z : ℕ) := ∀ x n, Ruta x z n → n≤h
def techo (z : ℕ) := 6*Nat.log 3 (z+1)+5

theorem crece (a : 6*k≤n) : 3^k*16384^n≤19683^n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [pow_add,pow_add,pow_mul,pow_mul,←mul_assoc,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.pow_le_pow_left (by decide) _)

theorem logaritmo (z : ℕ) : tope (techo z) z := by
  intro x n e
  have p := crece (show 6*(n/6)≤n by omega)
  have a := (Nat.le_mul_of_pos_right (19683^n) (Nat.succ_pos x)).trans (escala e)
  have g : 3^(n/6)≤z+1 := by
    rw [mul_comm] at p
    exact Nat.le_of_mul_le_mul_left (p.trans a) (by positivity)
  have := Nat.le_log_of_pow_le (by decide) g
  rw [techo];omega

theorem positivo (p : Ruta x z n) (l : 0<n) : recibe n z := by
  rcases primera p with g|⟨d,y,_,_,f,_⟩
  · omega
  cases d <;> rw [enlace] at f <;> exact ⟨_,x,_,f.1,rfl,p⟩

theorem atraviesa (p : Ruta x z m) (a : h<m) :
    recibe (h+1) z ∨ recibe (h+2) z := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases g : m=h+1
    · subst m;exact .inl (positivo p (by omega))
    by_cases g : m=h+2
    · subst m;exact .inr (positivo p (by omega))
    rcases primera p with e|⟨d,y,n,_,_,l,u⟩
    · omega
    have := ancho d
    exact ih n (by omega) l (by omega)

theorem dos_huecos : tope h z ↔ ¬recibe (h+1) z ∧ ¬recibe (h+2) z := by
  constructor
  · intro e
    constructor <;> rintro ⟨_,x,_,_,_,p⟩ <;> have := e _ _ p <;> omega
  rintro ⟨a,b⟩ x n e
  exact le_of_not_gt fun g=>(atraviesa e g).elim a b

theorem dos_salidas : terminal z ↔ ¬parte 1 z ∧ ¬parte 2 z := by
  constructor
  · intro e
    constructor <;> rintro ⟨_,x,_,_,_,p⟩ <;> have := e _ _ p <;> omega
  rintro ⟨a,b⟩ x n e
  by_contra t
  exact (CodexBUmbralDeUnaRuta.cruce (positiva e (by omega)) (show 1≤n by omega)).elim a b

end CodexBAlturaDeUnGrupo
#print axioms CodexBAlturaDeUnGrupo.logaritmo
#print axioms CodexBAlturaDeUnGrupo.atraviesa
#print axioms CodexBAlturaDeUnGrupo.dos_huecos
#print axioms CodexBAlturaDeUnGrupo.dos_salidas
