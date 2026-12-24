import CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular

/- Codex B · R1599 · Avocetas. Si la lista completa se repite desde n, todas las decisiones reales coinciden con las comparaciones de pendientes incluso debajo del borde. -/
namespace CodexBAvocetasLoQueUnaListaDebeConservarAlSubir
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
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)

def Acuerdo (D K n : ℕ) := ∀d≤D,∀k≤K,Dentro n d k ↔ Gana n d k

theorem acuerdo (a : Lista n I) (t : Fila n I) (D K : ℕ) : Acuerdo D K n := by
  obtain ⟨A,p,l⟩ := t
  let H := max D K
  let P := periodo D K
  let r := borde H+1
  let q := A*r
  have e : n+P*q=A*(P*r)+n := by unfold q;ring
  have g : Lista (n+P*q) I := e.symm ▸ l (P*r)
  have u : 0<P := by unfold P periodo;positivity
  have z : borde H<n+P*q := by
    have b := Nat.le_mul_of_pos_left r p
    have f := Nat.le_mul_of_pos_left (A*r) u
    exact lt_of_lt_of_le (show borde H<r by exact Nat.lt_succ_self _)
      (b.trans (f.trans (Nat.le_add_left ..)))
  intro d w k v
  have h : Dentro n d k ↔ Dentro (n+P*q) d k := (sirve a d k).trans (sirve g d k).symm
  exact h.trans ((decide_rectangulo z (w.trans (le_max_left ..)) (v.trans (le_max_right ..))).trans
    (gana (q:=q) w v))

theorem alta (h : borde H<n) (u : D≤H) (v : K≤H) : Acuerdo D K n :=
  fun _ l _ t=>decide_rectangulo h (l.trans u) (t.trans v)

theorem anclas (t : Anclas n I) (p : 3∣m) : Anclas (n+m) I := by
  exact ⟨t.1,t.2.imp_right fun h=>⟨dvd_add h.1 p,h.2⟩⟩

end CodexBAvocetasLoQueUnaListaDebeConservarAlSubir
#print axioms CodexBAvocetasLoQueUnaListaDebeConservarAlSubir.acuerdo
#print axioms CodexBAvocetasLoQueUnaListaDebeConservarAlSubir.alta
#print axioms CodexBAvocetasLoQueUnaListaDebeConservarAlSubir.anclas
