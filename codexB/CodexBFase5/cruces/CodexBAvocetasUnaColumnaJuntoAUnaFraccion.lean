import CodexBAvocetasOnceEsElPrimerMargenComun

/- Codex B · R1132 · Avocetas. Se elige una columna a distancia dos a la b más e del borde. Cada rama admite una descripción con el mismo error inicial e. -/
namespace CodexBAvocetasUnaColumnaJuntoAUnaFraccion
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

def indice (b s e : ℕ) := 2^(b+s)-(2^b+e)
def rama (b s e p : ℕ) := numero 0 1 (b+s) (indice b s e) p
def coef (s p : ℕ) := 2^s*(p+1)-1

theorem mas (s p : ℕ) : coef s p+1=2^s*(p+1) :=
  Nat.sub_add_cancel (show 0<2^s*(p+1) by positivity)

theorem cabe (h : e≤2^b) (l : 1≤s) : 2^b+e≤2^(b+s) := by
  have z := Nat.mul_le_mul_left (2^b) (Nat.pow_le_pow_right (by decide : 0<2) l)
  rw [pow_add]
  omega

theorem delante (h : e≤2^b) (l : 1≤s) (p : ℕ) :
    rama b s e p+e=2^b*coef s p := by
  have a := cabe h l
  have u : 2^b*coef s p+2^b=2^(b+s)*p+2^(b+s) := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,mas,pow_add];ring
  simp only [rama,numero,CodexBTodasLasClasesEnCadaLinea.linea,indice,zero_add,one_mul]
  omega

theorem prefijo (h : e≤2^b) (l : 1≤s) (f : i≤b) (p : ℕ) :
    iterar i (rama b s e p)+retro i e=escala i e*(2^(b-i)*coef s p) := by
  have z : rama b s e p+e=2^i*(2^(b-i)*coef s p) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le f,delante h l]
  have v := simultanea z
  rw [comun z] at v
  exact v

theorem llega (h : e≤2^b) (l : 1≤s) (p : ℕ) :
    iterar b (rama b s e p)+retro b e=escala b e*coef s p := by
  simpa only [Nat.sub_self,pow_zero,one_mul] using prefijo h l le_rfl p

end CodexBAvocetasUnaColumnaJuntoAUnaFraccion
#print axioms CodexBAvocetasUnaColumnaJuntoAUnaFraccion.mas
#print axioms CodexBAvocetasUnaColumnaJuntoAUnaFraccion.cabe
#print axioms CodexBAvocetasUnaColumnaJuntoAUnaFraccion.delante
#print axioms CodexBAvocetasUnaColumnaJuntoAUnaFraccion.prefijo
#print axioms CodexBAvocetasUnaColumnaJuntoAUnaFraccion.llega
