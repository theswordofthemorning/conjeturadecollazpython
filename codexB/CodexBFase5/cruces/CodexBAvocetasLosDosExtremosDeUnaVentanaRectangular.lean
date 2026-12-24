import CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde

/- Codex B · R1598 · Avocetas. Con los dos extremos necesarios para una progresión, copiar las respuestas de un rectángulo que contiene la lista da la misma lista completa. -/
namespace CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}

def Cabe (D K : ℕ) (I : Finset (ℕ × ℕ)) := ∀t∈I,t.1≤D ∧ t.2≤K
def Mismas (D K n m : ℕ) := ∀d≤D,∀k≤K,Dentro m d k ↔ Dentro n d k

theorem misma (t : Mismas D K n m) (l : d≤D) (u : k≤K) :
    Esquina m d k ↔ Esquina n d k := by
  rw [minima,minima,t d l k u]
  refine and_congr_right fun _=>?_
  constructor
  · intro a i b j c r
    exact a i b j c ((t i (b.trans l) j (c.trans u)).mpr r)
  intro a i b j c r
  exact a i b j c ((t i (b.trans l) j (c.trans u)).mp r)

theorem pasa (a : Lista n I) (c : Cabe D K I) (t : Mismas D K n m)
    (f : Anclas m I) : Lista m I := by
  have v (d k : ℕ) (h : (d,k)∈I) : Esquina m d k :=
    (misma t (c _ h).1 (c _ h).2).mpr ((a d k).mp h)
  intro d k
  refine ⟨v d k,fun u=>?_⟩
  obtain ⟨⟨i,b⟩,q⟩ := f
  have r : d≤ i := le_of_not_gt fun h=>h.ne
    (u.2 i h.le 0 (Nat.zero_le _) (v i 0 b).1).1
  have w (j s : ℕ) (z : (j,s)∈I) (l : j≤d) : k≤K :=
    (show k≤s from le_of_not_gt fun h=>h.ne (u.2 j l s h.le (v _ _ z).1).2).trans (c _ z).2
  have g : k≤K := by
    rcases q with ⟨j,z⟩|⟨h,j,z⟩
    · exact w 0 j z (Nat.zero_le _)
    exact w 1 j z (Nat.pos_of_ne_zero fun e=>no_cero (k:=k) h (e ▸ u.1))
  exact (a _ _).mpr ((misma t (r.trans (c _ b).1) g).mp u)

end CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular
#print axioms CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular.misma
#print axioms CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular.pasa
