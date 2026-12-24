import CodexBAvocetasUnaColumnaJuntoAUnaFraccion

/- Codex B · R1133 · Avocetas. Se controla cada reloj antes y después de la fecha b. La escala central sólo depende del peso y el error normalizado no pasa de un dieciseisavo. -/
namespace CodexBAvocetasMedirCualquierReloj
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

def Cerca (c U V : ℕ) :=
  16*c*V≤16*U+V ∧ 16*U≤16*c*V+V

def Vista (b s e p i : ℕ) :=
  ∃ a≤ i, Cerca (coef s p) (2^i*iterar i (rama b s e p)) (2^b*3^a)

theorem antes (h : 16*e≤2^b) (l : 1≤s) (f : i≤b) (p : ℕ) :
    Vista b s e p i := by
  refine ⟨cuenta i e,CodexBAvocetasLasDosEscalasDelReflejo.tope ..,?_⟩
  have u : 2^i*(iterar i (rama b s e p)+retro i e)=coef s p*(2^b*escala i e) := by
    rw [prefijo (by omega) l f,mul_left_comm (2^i),←mul_assoc (2^i),←pow_add,
      Nat.add_sub_of_le f]
    ring
  have v : 16*(2^i*retro i e)≤2^b*escala i e := by
    calc
      _ ≤ 16*(escala i e*e) := Nat.mul_le_mul_left 16 (cae ..)
      _ = 16*e*escala i e := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  change Cerca (coef s p) _ (2^b*escala i e)
  unfold Cerca
  rw [mul_assoc 16 (coef s p),←u,mul_add]
  constructor <;> omega

theorem luego (h : 16*e≤2^b) (l : 1≤s) (g : 16*2^n≤escala b e) (p : ℕ) :
    Vista b s e p (b+n) := by
  let y := iterar b (rama b s e p)
  let a := peso n y
  have w : cuenta b e+a≤b+n := Nat.add_le_add
    (CodexBAvocetasLasDosEscalasDelReflejo.tope ..) (pocos ..)
  refine ⟨cuenta b e+a,w,?_⟩
  have u : 2^(b+n)*iterar (b+n) (rama b s e p)+2^b*3^a*retro b e=
      coef s p*(2^b*3^(cuenta b e+a))+2^b*extra n y := by
    rw [sumar,pow_add,pow_add,mul_assoc,(adicion ..).1]
    have v : y+retro b e=3^cuenta b e*coef s p := llega (by omega) l p
    change 2^b*(3^a*y+extra n y)+_=_
    calc
      _ = 2^b*3^a*(y+retro b e)+2^b*extra n y := by ring
      _ = _ := by rw [v];ring
  have x : 16*(2^b*3^a*retro b e)≤2^b*3^(cuenta b e+a) := by
    rw [pow_add]
    calc
      _ = 3^a*(16*(2^b*retro b e)) := by ring
      _ ≤ 3^a*(16*(escala b e*e)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cae ..))
      _ = 16*e*(escala b e*3^a) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have z : 16*(2^b*extra n y)≤2^b*3^(cuenta b e+a) := by
    have j : extra n y≤2^n*3^a := (Nat.le_mul_of_pos_left _ (by decide : 0<6)).trans (seis ..)
    rw [pow_add,mul_left_comm 16 (2^b)]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 16 j).trans
      (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ g))
  unfold Cerca
  rw [mul_assoc 16 (coef s p)]
  constructor <;> omega

end CodexBAvocetasMedirCualquierReloj
#print axioms CodexBAvocetasMedirCualquierReloj.antes
#print axioms CodexBAvocetasMedirCualquierReloj.luego
