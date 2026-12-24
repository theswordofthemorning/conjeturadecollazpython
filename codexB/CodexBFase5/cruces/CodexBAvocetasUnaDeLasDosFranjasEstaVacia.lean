import CodexBAvocetasElDeterminanteDeDosEscalas

/- Codex B · R1138 · Avocetas. Si B es al menos 32 veces la cota D, las franjas de B y de B al cuadrado no pueden contener las dos una de las razones exigidas. -/
namespace CodexBAvocetasUnaDeLasDosFranjasEstaVacia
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
open CodexBAvocetasDosLogaritmosEnUnaFranja (recta Estrecha estrecha)
open CodexBAvocetasElDeterminanteDeDosEscalas (incompatible)

theorem tamano {x b d : ℝ} (a : 1≤d) (l : 32*d≤b)
    (g : 1≤8*b*x) (h : b*x≤2) : 0<x ∧ 16*d*x≤1 := by
  have u : 0<x := pos_of_mul_pos_right (by linarith : 0<8*b*x) (by linarith)
  exact ⟨u,by nlinarith only [mul_le_mul_of_nonneg_right l u.le,h]⟩

theorem distancia {x y b d : ℝ} (a : 1≤d) (l : 32*d≤b)
    (g : 1≤8*b*x) (h : (b*b)*y≤2) (v : 0<y) : d*y<x := by
  have e : 0<b := by linarith
  have r := mul_le_mul_of_nonneg_right l (mul_pos e v).le
  apply lt_of_mul_lt_mul_left _ e.le
  linarith only [r,h,g]

theorem dos (h : 1≤D) (l : 32*D≤B) (u : Estrecha B D)
    (v : Estrecha (B*B) D) : False := by
  obtain ⟨i,j,r,c,f⟩ := u
  obtain ⟨m,n,s,g,b⟩ := v
  push_cast at g b
  have a : 1≤(D:ℝ) := by exact_mod_cast h
  have p : 32*(D:ℝ)≤(B:ℝ) := by exact_mod_cast l
  have q : 32*(D:ℝ)≤(B:ℝ)*B := by nlinarith
  have e := tamano a p c f
  have z := tamano a q g b
  exact incompatible a (by exact_mod_cast r) (by exact_mod_cast s)
    e.1 z.1 e.2 z.2 (distancia a p c b z.1)

theorem una (h : 1≤D) (l : 32*D≤B) : ¬Casi B D ∨ ¬Casi (B*B) D := by
  by_cases e : Casi B D
  · right
    intro f
    exact dos h l (estrecha (by omega) e) (estrecha (by nlinarith) f)
  exact Or.inl e

end CodexBAvocetasUnaDeLasDosFranjasEstaVacia
#print axioms CodexBAvocetasUnaDeLasDosFranjasEstaVacia.tamano
#print axioms CodexBAvocetasUnaDeLasDosFranjasEstaVacia.distancia
#print axioms CodexBAvocetasUnaDeLasDosFranjasEstaVacia.dos
#print axioms CodexBAvocetasUnaDeLasDosFranjasEstaVacia.una
