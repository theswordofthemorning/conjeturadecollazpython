import CodexBEscalaCiclo

/- Codex B · Cota uniforme del margen cuando la órbita periódica
   no pasa por el 1. Se mantiene visible el parámetro m para reutilizar
   cualquier cota inferior demostrada para los impares de un ciclo. -/
namespace CodexBBrechaCiclo
open Hienas CodexBRelojCiclico CodexBSaldoRelativo IgualdadIdentitaria
open CodexBEscalaCiclo CodexBCotaCiclo Function
variable {d z s x m a b : ℕ}

def Suelo (m x : ℕ) := ∀ i, C^[i] x%2=1 → m≤C^[i] x

theorem producto (d : ℕ) (g : Suelo m x) :
    m^triples d x*(2^mitades d x*C^[d] x)≤(3*m+1)^triples d x*x := by
  induction d generalizing x with
  | zero => simp [mitades,triples]
  | succ d ih =>
    have h := ih (x:=C x) (by intro i;rw [←iterate_succ_apply];exact g _)
    rw [mitades,triples,iterate_succ_apply]
    by_cases p : x%2=0
    · rw [ite_eq_left p,ite_eq_left p,zero_add,pow_add,pow_one,mul_assoc,mul_left_comm _ 2]
      apply (Nat.mul_le_mul_left 2 h).trans
      rw [mul_left_comm 2,show 2*C x=x by rw [C_par p];omega]
    rw [ite_eq_right p,ite_eq_right p,zero_add,pow_add,pow_add,pow_one,pow_one,mul_assoc]
    apply (Nat.mul_le_mul_left m h).trans
    rw [mul_left_comm m,mul_assoc,mul_left_comm (3*m+1)]
    apply Nat.mul_le_mul_left
    rw [C_impar (by omega)]
    have t : m≤x := g 0 (by change x%2=1;omega)
    nlinarith

theorem vuelta_sup (v : 0<z) (g : Suelo m (final z s)) :
    m^W z s*2^H z s≤(3*m+1)^W z s := by
  have e := producto (largo z s) g
  rw [vuelta,←mul_assoc] at e
  exact Nat.le_of_mul_le_mul_right e (punto v _)

theorem pendiente (v : 0<z) (p : 0<largo z s) (g : Suelo m (final z s))
    (t : (3*m+1)^a<m^a*2^b) : a*H z s<b*W z s := by
  have f := Nat.pow_le_pow_left (vuelta_sup v g) a
  have r := Nat.pow_lt_pow_left t (CodexBRelojCiclico.impares v p).ne'
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm (W z s) a,
    Nat.mul_comm (H z s)] at f
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at r
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_mul_lt_mul_left (f.trans_lt r))

theorem siete (v : 0<z) (g : ¬Identicos z 1) (s : ℕ) : Suelo 7 (final z s) := by
  intro i p
  have t : 0<C^[i] (final z s) := punto (punto v s) i
  by_contra! l
  have a : ∃ j, C^[j] (C^[i] (final z s))=1 := by
    rcases (show C^[i] (final z s)=1 ∨ C^[i] (final z s)=3 ∨
      C^[i] (final z s)=5 by omega) with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨7,by rw [e];decide⟩
    exact ⟨5,by rw [e];decide⟩
  obtain ⟨j,q⟩ := a
  apply g
  refine ⟨j+(i+s),0,?_⟩
  rw [avance,iterate_add_apply,iterate_add_apply]
  exact q

theorem separa (v : 0<z) (p : 0<largo z s) (g : ¬Identicos z 1) :
    (1:ℝ)/8<razon (H z s) (W z s) ∧ razon (H z s) (W z s)<1/5 := by
  have l := pendiente (a:=3) (b:=5) v p (siete v g s) (by decide)
  have u := inferior v p
  have r : 0<(H z s:ℝ)+W z s := by have := divisiones p;positivity
  rw [razon,lt_div_iff₀ r,div_lt_iff₀ r]
  have a : 3*(H z s:ℝ)<5*W z s := by exact_mod_cast l
  have b : 3*(W z s:ℝ)<2*H z s := by exact_mod_cast u
  constructor <;> linarith

end CodexBBrechaCiclo
#print axioms CodexBBrechaCiclo.producto
#print axioms CodexBBrechaCiclo.pendiente
#print axioms CodexBBrechaCiclo.siete
#print axioms CodexBBrechaCiclo.separa
