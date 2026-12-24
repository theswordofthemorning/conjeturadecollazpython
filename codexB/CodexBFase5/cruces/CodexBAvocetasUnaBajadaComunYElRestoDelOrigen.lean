import CodexBAvocetasUnaEsquinaEnCadaBajadaElegida

/- Codex B · R1553 · Avocetas. Se puede exigir que todos los orígenes sean múltiplos de tres y que hayan bajado en una misma fecha sin perder ninguna esquina garantizada. -/
namespace CodexBAvocetasUnaBajadaComunYElRestoDelOrigen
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
open CodexBAvocetasNadieSeAdelantaDuranteLaSubida (libre)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open Filter Topology
variable {α β γ ε : ℝ}
open CodexBAvocetasDosRazonesCasiIguales (junta razon)
open CodexBAvocetasAjustarElPasoPorUnMultiplo (ajusta)
variable {P Q₀ : Finset ℕ}
open CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso (periodo cumple conserva)
open CodexBAvocetasUnConjuntoDeAlturasCompatibles (valor Lista mueve cantidad sube agrega)
open CodexBAvocetasTantasAlturasComoSeQuiera (Juntas muchas)
open CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas (Alineadas alinea)
open CodexBAvocetasLaDobleDesigualdadDelAjuste (Ajuste entero previo)
open CodexBAvocetasLaEleccionDeLaBasePorDosRestos (altas)
open CodexBAvocetasLaSubidaYLaBajadaElegidas (Camino realiza altura subida)
open CodexBAvocetasLaEntradaDesdeOtraSubida (socio)
open CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta (anterior)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (inferior)
open CodexBAvocetasUnaEsquinaEnCadaBajadaElegida (todas)

theorem baja (t : Camino K R E n b) (p : 1<b) (r : R<E) :
    iterar (R+E) n<n := by
  have h := altura t (le_refl E)
  have u : 3^R*2≤2^E*2^R := by
    have l := Nat.pow_le_pow_left (by decide : 3≤2*2) R
    rw [mul_pow] at l
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show R+1≤E from r)
    rw [pow_succ] at v
    exact (Nat.mul_le_mul_right 2 l).trans
      (by rw [mul_right_comm];exact Nat.mul_le_mul_right _ v)
  have z := Nat.mul_le_mul_right b u
  rw [mul_assoc (2^E),←t.1] at z
  have g : 0<n := by
    have f := Nat.le_mul_of_pos_left b (by positivity : 0<2^R)
    have s := t.1
    omega
  have w : 2^E*(n+1)≤2^E*n*2 :=
    (Nat.mul_le_mul_left _ (show n+1≤n*2 by omega)).trans_eq (mul_assoc ..).symm
  have i : 3^R*b*2≤2^E*n*2 := by rw [mul_right_comm];exact z.trans w
  have q := Nat.le_of_mul_le_mul_right i (by decide : 0<2)
  exact Nat.lt_of_mul_lt_mul_left (show 2^E*iterar (R+E) n<2^E*n by omega)

theorem amplia (a : Alineadas P K R) : Alineadas P (K+1) R := by
  intro e t
  obtain ⟨z,k,r,u,v⟩ := a e t
  exact ⟨z,k,Nat.le_succ_of_le r,u,v⟩

theorem resto (t : Camino (K+1) R E n b) : 3∣n :=
  dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero K)) t.2.1

end CodexBAvocetasUnaBajadaComunYElRestoDelOrigen
#print axioms CodexBAvocetasUnaBajadaComunYElRestoDelOrigen.baja
#print axioms CodexBAvocetasUnaBajadaComunYElRestoDelOrigen.amplia
#print axioms CodexBAvocetasUnaBajadaComunYElRestoDelOrigen.resto
