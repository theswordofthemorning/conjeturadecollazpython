import GaoLiteral
import CodexBMediaProgresion

/- Codex B · Un reloj que cobra uno por dividir y c por el paso 3x+1.
   Las coalescencias del artículo I conservan todos esos relojes a la vez. -/
namespace CodexBDensidadGao
open Hienas CodexBMediaProgresion Finset Filter Topology
open CodexBPromedioSigno (media)
open Auditoria.Arbol (acum)
open scoped Classical
noncomputable section
variable {f : ℕ → ℝ} {F : ℕ → ℕ → ℝ} {c i x k n : ℕ}

def junta (n : ℕ) := ∃ j, coalescen n j
def indicador (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0

theorem cuenta (P : ℕ → Prop) (n : ℕ) :
    media (indicador P) n=(((range n).filter P).card:ℝ)/n := by
  simp only [media,acum,indicador,sum_boole]

theorem gao : Tendsto (media (indicador junta)) atTop (𝓝 1) := by
  have t : Tendsto d atTop (𝓝 1) := GaoLiteral.conjetura_gao_literal.2
  exact t.congr' (Eventually.of_forall fun i=>(cuenta junta i).symm)

theorem exterior : Tendsto (media (indicador (fun n=>¬junta n))) atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x:=(1:ℝ))).sub gao
  rw [sub_self] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n h
  have z := card_filter_add_card_filter_not (s:=range n) junta
  rw [card_range] at z
  have q : (((range n).filter junta).card:ℝ)+((range n).filter (fun i=>¬junta i)).card=n :=
    by exact_mod_cast z
  have e : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [cuenta,cuenta]
  field_simp
  apply sub_eq_iff_eq_add'.mpr
  refine q.symm.trans ?_
  congr 4

theorem suave (u : ∀ n, 0≤f n ∧ f n≤1) (h : ∀ n, junta n → f n=f (n+1)) : Suave f := by
  apply squeeze_zero _ _ exterior
  · exact fun i=>div_nonneg (sum_nonneg fun _ _=>abs_nonneg _) (by positivity)
  intro i
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n _
  by_cases v : junta n
  · simp [variacion,h n v,indicador,v]
  simp only [variacion,indicador,not_false_eq_true,v,ite_true]
  exact abs_sub_le_iff.mpr ⟨by linarith only [u n,u (n+1)],by linarith only [u n,u (n+1)]⟩

def saldo (c k x : ℕ) := mitades k x+c*triples k x
def cobra (c x : ℕ) := if x%2=0 then 1 else c

theorem cero (c x : ℕ) : saldo c 0 x=0 := by simp [saldo,mitades,triples]

theorem uno (c k x : ℕ) : saldo c (k+1) x=cobra c x+saldo c k (C x) := by
  unfold saldo cobra
  rw [mitades,triples]
  split <;> ring

theorem suma (c k l x : ℕ) :
    saldo c (k+l) x=saldo c k x+saldo c l (C^[k] x) := by
  induction k generalizing x with
  | zero => simp [cero]
  | succ k ih => rw [Nat.succ_add,uno,uno,ih,Function.iterate_succ_apply,add_assoc]

structure Reloj (c : ℕ) (F : ℕ → ℕ → ℝ) : Prop where
  acotado : ∀ i x, 0≤F i x ∧ F i x≤1
  paso : ∀ i x, F i x=F (i+cobra c x) (C x)

theorem avanza (h : Reloj c F) (i k x : ℕ) :
    F i x=F (i+saldo c k x) (C^[k] x) := by
  induction k generalizing i x with
  | zero => simp [cero]
  | succ k ih => rw [uno,←add_assoc,Function.iterate_succ_apply,←ih,h.paso i x]

theorem conserva (h : Reloj c F) (i n : ℕ) (a : junta n) :
    F i n=F i (n+1) := by
  obtain ⟨k,e,t,_⟩ := a
  have v : triples k n=triples k (n+1) := by
    have := suma_cuentas k n
    have := suma_cuentas k (n+1)
    omega
  rw [avanza h i k n,avanza h i k (n+1),e,saldo,saldo,t,v]

theorem regular (h : Reloj c F) (i : ℕ) : Suave (F i) :=
  suave (h.acotado i) (conserva h i)

theorem doble (h : Reloj c F) (i n : ℕ) : F i (2*n)=F (i+1) n := by
  rw [h.paso i (2*n),C_par (by omega),show 2*n/2=n by omega]
  simp [cobra]

theorem impar (h : Reloj c F) (i n : ℕ) :
    F i (2*n+1)=F (i+c+1) (3*n+2) := by
  rw [h.paso i (2*n+1),C_impar (by omega),show 3*(2*n+1)+1=2*(3*n+2) by omega,
    doble h,show cobra c (2*n+1)=c by unfold cobra;split <;> omega]

end
end CodexBDensidadGao
#print axioms CodexBDensidadGao.gao
#print axioms CodexBDensidadGao.exterior
#print axioms CodexBDensidadGao.regular
#print axioms CodexBDensidadGao.impar
