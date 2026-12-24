import CodexBAvocetasLosExponentesDeUnaCita

/- Codex B · R1136 · Avocetas. El logaritmo del cociente queda entre uno sobre ocho B y dos sobre B. Sólo se usan las desigualdades elementales del logaritmo. -/
namespace CodexBAvocetasDosLogaritmosEnUnaFranja
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)
open CodexBAvocetasLosExponentesDeUnaCita (Casi cancela cita)
open Real (log)

noncomputable def recta (u v : ℤ) := (u:ℝ)*log 2+(v:ℝ)*log 3
def Estrecha (B D : ℕ) :=
  ∃ u v : ℤ, |u|≤(D:ℤ) ∧ 1≤8*(B:ℝ)*recta u v ∧ (B:ℝ)*recta u v≤2

theorem entre {x y b : ℝ} (p : 0<y) (q : y<x) (a : 1≤b)
    (h : y≤4*b*(x-y)) (l : b*(x-y)≤2*y) :
    1≤8*b*log (x/y) ∧ b*log (x/y)≤2 := by
  have r := lt_trans p q
  have u := Real.log_le_sub_one_of_pos (div_pos r p)
  have v := Real.log_le_sub_one_of_pos (div_pos p r)
  rw [←inv_div,Real.log_inv,inv_div] at v
  constructor
  · calc
      1 ≤ 8*b*(1-y/x) := by
        rw [show 1-y/x=(x-y)/x by field_simp,←mul_div_assoc]
        apply (le_div_iff₀ r).mpr
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ b*(x/y-1) := mul_le_mul_of_nonneg_left u (by linarith)
    _ ≤ 2 := by
      rw [show x/y-1=(x-y)/y by field_simp,←mul_div_assoc]
      exact (div_le_iff₀ p).mpr l

theorem valor (a b i j : ℕ) :
    log (((2:ℝ)^j*3^a)/(2^i*3^b))=recta ((j:ℤ)-i) ((a:ℤ)-b) := by
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [recta,Real.log_pow,Int.cast_sub,Int.cast_natCast]
  ring

theorem estrecha (h : 1≤B) (l : Casi B D) : Estrecha B D := by
  obtain ⟨a,b,i,j,f,g,r,u,v⟩ := l
  refine ⟨(j:ℤ)-i,(a:ℤ)-b,by rw [abs_le];omega,?_⟩
  rw [←valor]
  have w := Nat.cast_sub r.le (R:=ℝ)
  apply entre (by positivity) (by exact_mod_cast r) (by exact_mod_cast h)
  · have e := (Nat.cast_le (α:=ℝ)).mpr u
    rw [Nat.cast_mul,Nat.cast_mul,w] at e
    push_cast at e
    exact e
  have e := (Nat.cast_le (α:=ℝ)).mpr v
  rw [Nat.cast_mul,w] at e
  push_cast at e
  exact e

end CodexBAvocetasDosLogaritmosEnUnaFranja
#print axioms CodexBAvocetasDosLogaritmosEnUnaFranja.entre
#print axioms CodexBAvocetasDosLogaritmosEnUnaFranja.valor
#print axioms CodexBAvocetasDosLogaritmosEnUnaFranja.estrecha
