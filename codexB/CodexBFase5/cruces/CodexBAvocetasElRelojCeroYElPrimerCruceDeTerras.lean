import CodexBAvocetasCuantosRivalesExigeCompararPendientes

/- Codex B · R1602 · Avocetas. Para el socio de plazo cero, la comparación de pendientes equivale exactamente al primer cruce de Terras dentro del plazo. -/
namespace CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras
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
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (copia encima corta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosRivalesQuePuedenGanar (radio)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasCuantosRivalesExigeCompararPendientes (hasta)

def Cruza (H n : ℕ) := ∃d≤H,3^peso d n<2^d
def Baja (H n : ℕ) := ∃d≤H,iterar d n<n

theorem mejora : Mejor n d 0 ↔ 3^peso d n<2^d := by
  unfold Mejor
  simp only [iterar,peso,pow_zero,one_mul,mul_one]
  constructor
  · rintro ⟨x,v,u⟩
    subst x
    rcases u with t|⟨t,q⟩
    · exact t
    have a := identidad d n
    rw [t] at a
    have r := Nat.mul_lt_mul_of_pos_left q (by positivity : 0<2^d)
    omega
  exact fun t=>⟨_,rfl,.inl t⟩

theorem coeficiente : Gana n H 0 ↔ Cruza H n := by
  constructor
  · rintro ⟨d,a,k,b,t⟩
    exact ⟨d,a,mejora.mp (by rwa [show k=0 by omega] at t)⟩
  rintro ⟨d,a,t⟩
  exact ⟨d,a,0,le_rfl,mejora.mpr t⟩

theorem primer_descenso : Dentro n H 0 ↔ Baja H n := by
  constructor
  · rintro ⟨d,a,k,b,t⟩
    exact ⟨d,a,eje.mp (by rwa [show k=0 by omega] at t)⟩
  rintro ⟨d,a,t⟩
  exact ⟨d,a,0,le_rfl,eje.mpr t⟩

theorem equivalen (h : Acuerdo H K n) (l : d≤H) : Baja d n ↔ Cruza d n := by
  rw [←primer_descenso,←coeficiente]
  exact h d l 0 (Nat.zero_le _)

theorem primero (p : ¬Gana n D K) : Previa D n := by
  intro j a
  exact le_of_not_gt fun t=>p ⟨j,a.le,0,Nat.zero_le _,mejora.mpr t⟩

end CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras
#print axioms CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.mejora
#print axioms CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.coeficiente
#print axioms CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.primer_descenso
#print axioms CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.equivalen
#print axioms CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.primero
