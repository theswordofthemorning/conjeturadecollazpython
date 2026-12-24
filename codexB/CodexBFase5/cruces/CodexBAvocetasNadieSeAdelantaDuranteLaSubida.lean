import CodexBAvocetasUnaFranjaInaccesibleDesdeMenores

/- Codex B · R1540 · Avocetas. Si n más uno es múltiplo de dos a la R y n es múltiplo de tres a la K, el rectángulo de plazos R y K no contiene encuentro alguno con un origen menor. -/
namespace CodexBAvocetasNadieSeAdelantaDuranteLaSubida
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)
open CodexBAvocetasUnaFranjaInaccesibleDesdeMenores (no_llega)

theorem prohibida (u : n+1=2^d*b) (t : 3^k∣n) (a : Cita n d k) : False := by
  obtain ⟨x,h,e⟩ := a
  rcases le_total k d with l|l
  · exact h.not_ge (pleno u k l x e)
  obtain ⟨j,w⟩ := Nat.exists_eq_add_of_le l
  rw [w,add_comm,sumar] at e
  have f : 3^j∣n := dvd_trans (pow_dvd_pow _ (by omega : j≤k)) t
  obtain ⟨C,p,y,z⟩ := misma u e
  exact no_llega f p h y z

theorem libre (u : 2^R∣n+1) (t : 3^K∣n) : ¬Dentro n R K := by
  rintro ⟨d,a,k,h,v⟩
  obtain ⟨b,l⟩ := dvd_trans (pow_dvd_pow _ a) u
  exact prohibida l (dvd_trans (pow_dvd_pow _ h) t) v

end CodexBAvocetasNadieSeAdelantaDuranteLaSubida
#print axioms CodexBAvocetasNadieSeAdelantaDuranteLaSubida.prohibida
#print axioms CodexBAvocetasNadieSeAdelantaDuranteLaSubida.libre
