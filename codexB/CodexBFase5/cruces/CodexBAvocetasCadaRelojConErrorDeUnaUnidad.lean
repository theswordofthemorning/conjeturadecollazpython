import CodexBAvocetasElPlazoQueNecesitaElAmarre

/- Codex B · R1146 · Avocetas. Dentro de un bloque binario de dos a la b columnas se puede variar todo el residuo inferior. El error de cada reloj al quitar la potencia principal no pasa de una unidad del coeficiente alto. -/
namespace CodexBAvocetasCadaRelojConErrorDeUnaUnidad
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R U V W X Y Z : ℕ}

def Entre (c U V : ℕ) := c*V≤U+V ∧ U≤c*V+V

def Reloj (b c x i : ℕ) :=
  ∃ a≤ i, Entre c (2^i*iterar i x) (2^b*3^a)

theorem primero (h : e≤2^b) (z : x+e=2^b*c) (f : i≤b) : Reloj b c x i := by
  have l : x+e=2^i*(2^(b-i)*c) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le f,z]
  have p := simultanea l
  rw [comun l] at p
  have n : 2^i*(iterar i x+retro i e)=c*(2^b*escala i e) := by
    rw [p,mul_left_comm (2^i),←mul_assoc (2^i),←pow_add,Nat.add_sub_of_le f]
    unfold escala
    ring
  have m : 2^i*retro i e≤2^b*escala i e := by
    rw [mul_comm (2^b)]
    exact (cae ..).trans (Nat.mul_le_mul_left _ h)
  refine ⟨cuenta i e,tope ..,?_⟩
  change Entre c _ (2^b*escala i e)
  unfold Entre
  rw [←n,mul_add]
  omega

theorem ultimo (h : e≤2^b) (z : x+e=2^b*c) (l : 2^n≤escala b e) :
    Reloj b c x (b+n) := by
  let y := iterar b x
  let a := peso n y
  have p : y+retro b e=3^cuenta b e*c := by
    have m := simultanea z
    rwa [comun z] at m
  have u : 2^(b+n)*iterar (b+n) x+2^b*3^a*retro b e=
      c*(2^b*3^(cuenta b e+a))+2^b*extra n y := by
    rw [sumar,pow_add,pow_add,mul_assoc,(adicion ..).1]
    change 2^b*(3^a*y+extra n y)+_=_
    calc
      _ = 2^b*3^a*(y+retro b e)+2^b*extra n y := by ring
      _ = _ := by rw [p];ring
  have v : 2^b*3^a*retro b e≤2^b*3^(cuenta b e+a) := by
    rw [pow_add,mul_right_comm]
    have m : retro b e≤escala b e := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2^b by positivity)
      rw [mul_comm (2^b) (escala b e)]
      exact (cae ..).trans (Nat.mul_le_mul_left _ h)
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m)
  have w : 2^b*extra n y≤2^b*3^(cuenta b e+a) := by
    rw [pow_add]
    have j : extra n y≤2^n*3^a := (Nat.le_mul_of_pos_left _ (by decide : 0<6)).trans (seis ..)
    exact Nat.mul_le_mul_left _ (j.trans (Nat.mul_le_mul_right _ l))
  refine ⟨cuenta b e+a,Nat.add_le_add (tope ..) (pocos ..),?_⟩
  unfold Entre
  omega

theorem reloj (h : e≤2^b) (z : x+e=2^b*c) (g : 2^Q≤2^b*escala b e)
    (u : i≤Q) : Reloj b c x i := by
  rcases le_total i b with f|f
  · exact primero h z f
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le f
  apply ultimo h z
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^b by positivity)
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) u).trans g

end CodexBAvocetasCadaRelojConErrorDeUnaUnidad
#print axioms CodexBAvocetasCadaRelojConErrorDeUnaUnidad.primero
#print axioms CodexBAvocetasCadaRelojConErrorDeUnaUnidad.ultimo
#print axioms CodexBAvocetasCadaRelojConErrorDeUnaUnidad.reloj
