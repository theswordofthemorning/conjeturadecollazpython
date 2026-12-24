import CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador

/- Codex B · R1596 · Avocetas. Los rectángulos de fechas propias hasta D y del socio hasta K tienen un período común dos elevado a D por tres elevado a K desde el borde aritmético. -/
namespace CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa origen)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon baja)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (cancela)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden firme)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (socio propio)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (bloque)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace cantidad empate)
open CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador (estable)

def periodo (D K : ℕ) := 2^D*3^K

theorem todo (l : d≤D) (t : k≤K) :
    Mejor (n+periodo D K*q) d k ↔ Mejor n d k := by
  rw [periodo,mul_assoc,show 2^D=2^d*2^(D-d) by rw [←pow_add,Nat.add_sub_of_le l],mul_assoc]
  exact estable (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ t) _) _) _)

theorem gana (l : d≤D) (t : k≤K) :
    Gana (n+periodo D K*q) d k ↔ Gana n d k := by
  constructor
  · rintro ⟨i,a,j,b,h⟩
    exact ⟨i,a,j,b,(todo (a.trans l) (b.trans t)).mp h⟩
  rintro ⟨i,a,j,b,h⟩
  exact ⟨i,a,j,b,(todo (a.trans l) (b.trans t)).mpr h⟩

theorem desde (h : borde H<n) (u : D≤H) (v : K≤H) (l : d≤D) (t : k≤K) (q : ℕ) :
    Dentro (n+periodo D K*q) d k ↔ Dentro n d k := by
  rw [decide_rectangulo (h.trans_le (Nat.le_add_right ..)) (l.trans u) (t.trans v),
    decide_rectangulo h (l.trans u) (t.trans v)]
  exact gana l t

theorem polinomio (a : Rhin) (h : H^15<3*n)
    (u : D≤H) (v : K≤H) (q : ℕ) :
    Dentro (n+periodo D K*q) D K ↔ Dentro n D K :=
  desde (Nat.lt_of_mul_lt_mul_left ((grado a H).trans_lt h)) u v le_rfl le_rfl q

end CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo
#print axioms CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.todo
#print axioms CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.gana
#print axioms CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.desde
#print axioms CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.polinomio
