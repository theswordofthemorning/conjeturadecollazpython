import CodexBAvocetasLoQueUnaListaDebeConservarAlSubir

/- Codex B · R1600 · Avocetas. Conocida la lista de n, se decide si empieza una progresión de copias exactas sin construir ningún origen mayor, con los dos extremos y las comparaciones por pendientes. -/
namespace CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen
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
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta anclas)

theorem copia (a : Lista n I) (c : Cabe D K I) (t : Anclas n I) (b : Acuerdo D K n)
    (u : D≤H) (v : K≤H) (r : 3∣periodo D K*q) (p : borde H<n+periodo D K*q) :
    Lista (n+periodo D K*q) I := by
  refine pasa a c ?_ (anclas t r)
  intro d l k w
  exact ((alta p u v d l k w).trans (gana l w)).trans (b d l k w).symm

theorem prueba (p : 0<n) (a : Lista n I) (c : Cabe D K I) :
    Fila n I ↔ Anclas n I ∧ Acuerdo D K n := by
  constructor
  · exact fun t=>⟨exige p t,acuerdo a t D K⟩
  rintro ⟨t,b⟩
  let H := max D K
  let m := 3*(borde H+1)
  have z : 0<m := by unfold m;positivity
  have u : 0<periodo D K := by unfold periodo;positivity
  refine ⟨periodo D K*m,by positivity,fun q=>?_⟩
  by_cases l : q=0
  · simpa [l] using a
  rw [mul_assoc,add_comm _ n]
  refine copia a c t b (le_max_left ..) (le_max_right ..) ?_ ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have y : borde H<m := by unfold m;omega
  have e := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero l)
  have f := Nat.le_mul_of_pos_left (m*q) u
  exact y.trans_le (e.trans (f.trans (Nat.le_add_left ..)))

theorem encima (a : Lista n I) (c : Cabe D K I) (u : D≤H) (v : K≤H) (h : borde H<n) :
    Fila n I ↔ Anclas n I :=
  (prueba (lt_of_le_of_lt (Nat.zero_le _) h) a c).trans (and_iff_left (alta h u v))

theorem corta (a : Lista n I) (c : Cabe D K I) (u : D≤H) (v : K≤H)
    (h : borde H<n) (t : Anclas n I) (g : 0<K) (q : ℕ) :
    Lista (n+periodo D K*q) I :=
  copia a c t (alta h u v) u v
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 g.ne') _) _)
    (h.trans_le (Nat.le_add_right ..))

end CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen
#print axioms CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen.copia
#print axioms CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen.prueba
#print axioms CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen.encima
#print axioms CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen.corta
