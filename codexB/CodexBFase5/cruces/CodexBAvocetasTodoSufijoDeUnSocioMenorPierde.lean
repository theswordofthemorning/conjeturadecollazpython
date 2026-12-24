import CodexBAvocetasElSufijoQuePagaElSumando

/- Codex B · R1401 · Avocetas. La comparación es estricta en el sufijo de un socio menor que llega a tiempo. -/
namespace CodexBAvocetasTodoSufijoDeUnSocioMenorPierde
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
open CodexBAvocetasElSumandoDeLaColumna (ultimo par impar_ultimo)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos misma_fecha)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (uniforme)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona)
open CodexBAvocetasElSufijoQuePagaElSumando (Paga sufijo)

theorem pierde (h : Elegida d n) (l : k≤d) (r : x<n)
    (e : iterar k x=iterar d n) (a : Paga k x j z) :
    2^d*3^peso j z<2^j*3^peso d n := by
  have b := a.salida.trans e
  have t := a.tiempo.trans l
  refine lt_of_le_of_ne (h.1 j t z b) ?_
  intro g
  have f : puntos d j z=puntos d d n := by
    rw [puntos,CodexBAvocetasLaPuntuacionDeCadaLlegada.ahora]
    have u : 2^j*(3^peso j z*2^(d-j))=2^j*3^peso d n := by
      rw [mul_left_comm,←pow_add,Nat.add_sub_of_le t,mul_comm]
      exact g
    exact Nat.eq_of_mul_eq_mul_left (by positivity) u
  obtain ⟨q,w⟩ := misma_fecha f
  have v := a.tiempo
  have c := a.largo (by omega)
  have o : j=d := by omega
  subst j
  subst z
  exact r.not_ge (h.2 x w b)

theorem comun (e : iterar k x=iterar d n) (a : Paga k x j z) :
    (2^j*3^peso d n)*(3*n)≤(2^d*3^peso j z)*(3*x+peso k x) := by
  have b := (Nat.le_add_right (3^peso d n*n) (extra d n)).trans_eq (identidad d n).symm
  rw [←e] at b
  calc
    _ = 2^j*(3*(3^peso d n*n)) := by ring
    _ ≤ 2^j*(3*(2^d*iterar k x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)
    _ = 2^d*(2^j*(3*iterar k x)) := by ring
    _ ≤ _ := by rw [mul_assoc (2^d) (3^peso j z)];exact Nat.mul_le_mul_left _ a.coste

end CodexBAvocetasTodoSufijoDeUnSocioMenorPierde
#print axioms CodexBAvocetasTodoSufijoDeUnSocioMenorPierde.pierde
#print axioms CodexBAvocetasTodoSufijoDeUnSocioMenorPierde.comun
