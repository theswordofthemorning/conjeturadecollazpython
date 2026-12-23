import CodexBEscalaRealDeRutas

/- Codex B · A fecha exacta, y también al rebasar esa fecha,
   el número de inicios por intervalo crece con la misma razón. -/
namespace CodexBRazonDeLaEscala
open CodexBRecurrenciaDeUves CodexBUmbralDeUnaRuta
open CodexBVentanaDeRutas CodexBEscalaRealDeRutas
noncomputable section

def razon : ℝ := 30+Real.sqrt 7520

theorem cotas : 116<razon ∧ razon<117 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤7520)
  have f := Real.sqrt_nonneg 7520
  rw [razon]
  constructor <;> nlinarith

theorem ecuacion : razon^2=60*razon+6620 := by
  rw [razon]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤7520)]

theorem razon_pos : 0<razon := lt_trans (by norm_num) cotas.1

theorem orden (n : ℕ) :
    razon^n≤2*((secuencia 1 n:ℕ):ℝ) ∧ ((secuencia 1 n:ℕ):ℝ)≤razon^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [secuencia]
    | 1 =>
      rw [secuencia,show CodexBPesoFormal.A (1:ℕ)=60 by decide]
      norm_num
      constructor <;> linarith [cotas.1,cotas.2]
    | k+2 =>
      have e : razon^(k+2)=60*razon^(k+1)+6620*razon^k := by
        rw [pow_add,ecuacion];ring
      rw [sin_peso,e]
      push_cast
      obtain ⟨p,q⟩ := ih k (by omega)
      obtain ⟨l,m⟩ := ih (k+1) (by omega)
      constructor <;> linarith

theorem misma_escala (s n : ℕ) :
    3400*razon^n≤((ventana (larga n) s (ancho n)).card:ℝ) ∧
    ((ventana (larga n) s (ancho n)).card:ℝ)≤802400*razon^n := by
  obtain ⟨a,b⟩ := dos_cotas s n
  have h : 6800*((secuencia 1 n:ℕ):ℝ)≤((ventana (larga n) s (ancho n)).card:ℝ) :=
    by exact_mod_cast a
  have g : ((ventana (larga n) s (ancho n)).card:ℝ)≤
      6800*(((secuencia 1 n:ℕ):ℝ)+((secuencia 1 (n+1):ℕ):ℝ)) := by exact_mod_cast b
  have e : razon^(n+1)≤117*razon^n := by
    rw [pow_succ,mul_comm];exact mul_le_mul_of_nonneg_right cotas.2.le (pow_nonneg razon_pos.le _)
  constructor
  · linarith [(orden n).1]
  linarith [(orden n).2,(orden (n+1)).2]

end
end CodexBRazonDeLaEscala
#print axioms CodexBRazonDeLaEscala.ecuacion
#print axioms CodexBRazonDeLaEscala.orden
#print axioms CodexBRazonDeLaEscala.misma_escala
