import CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho

/- Codex B · R1383 · Avocetas. Comparar los multiplicadores por enteros permite escoger una sola llegada por destino. -/
namespace CodexBAvocetasLaPuntuacionDeCadaLlegada
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa tercios origen)
open CodexBAvocetasLosRivalesQuePuedenGanar (cerca radio)
open CodexBAvocetasUnConcursoEnUnIntervaloFinito (Caja reduce inicio desempata)
open CodexBAvocetasUnaFranjaDeUnTercioDelPeso (exacta lectura comun)
open CodexBAvocetasLaVentajaDeUnPesoMenor (estricto)

def puntos (d k x : ℕ) := 3^peso k x*2^(d-k)

theorem ahora (d x : ℕ) : puntos d d x=3^peso d x := by
  simp [puntos]

theorem escala (l : j≤k) (t : k≤d) :
    puntos d j y≤puntos d k x ↔ 2^k*3^peso j y≤2^j*3^peso k x := by
  rw [←producto l,puntos,puntos,show d-j=k-j+(d-k) by omega,
    pow_add,←mul_assoc]
  exact ⟨fun h=>Nat.le_of_mul_le_mul_right h (by positivity),Nat.mul_le_mul_right _⟩

theorem misma_fecha (h : puntos d k x=puntos d d n) :
    d≤k ∧ peso k x=peso d n := by
  rw [ahora,puntos] at h
  have a := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(d-k))).trans h.le
  have u := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp a
  have b : peso k x=peso d n := by
    by_contra! v
    have c := estricto (lt_of_le_of_ne u v) h.le
    have e := Nat.mul_lt_mul_of_pos_left c (by positivity : 0<3^peso k x)
    rw [←pow_add,Nat.add_sub_of_le u,h] at e
    exact lt_irrefl _ e
  rw [b] at h
  have q := Nat.le_of_mul_le_mul_left
    (show 3^peso d n*2^(d-k)≤3^peso d n*1 by rw [mul_one,h]) (by positivity)
  have t := Nat.lt_two_pow_self (n:=d-k)
  exact ⟨by omega,b⟩

end CodexBAvocetasLaPuntuacionDeCadaLlegada
#print axioms CodexBAvocetasLaPuntuacionDeCadaLlegada.ahora
#print axioms CodexBAvocetasLaPuntuacionDeCadaLlegada.escala
#print axioms CodexBAvocetasLaPuntuacionDeCadaLlegada.misma_fecha
