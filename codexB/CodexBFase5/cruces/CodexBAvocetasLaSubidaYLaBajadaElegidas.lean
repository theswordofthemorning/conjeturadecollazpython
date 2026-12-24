import CodexBAvocetasLaEleccionDeLaBasePorDosRestos

/- Codex B · R1549 · Avocetas. Las dos congruencias del factor garantizan los R pasos impares, las E divisiones y el rectángulo sin rival en la subida. -/
namespace CodexBAvocetasLaSubidaYLaBajadaElegidas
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

def Camino (K R E n b : ℕ) :=
  n+1=2^R*b ∧ 3^K∣n ∧ 2^E∣iterar R n

theorem realiza (p : 0<b) (a : 2^R*b≡1 [MOD 3^K]) (l : 3^R*b≡1 [MOD 2^E]) :
    Camino K R E (2^R*b-1) b := by
  have u : 0<2^R*b := by positivity
  have t : 2^R*b-1+1=2^R*b := Nat.sub_add_cancel u
  refine ⟨t,(Nat.modEq_iff_dvd' u).mp a.symm,?_⟩
  have z := salida t
  have g : 1≤3^R*b := by omega
  rw [show iterar R (2^R*b-1)=3^R*b-1 by omega]
  exact (Nat.modEq_iff_dvd' g).mp l.symm

theorem altura (t : Camino K R E n b) (l : e≤E) :
    2^e*iterar (R+e) n+1=3^R*b := by
  obtain ⟨x,h⟩ := dvd_trans (pow_dvd_pow _ l) t.2.2
  have v := salida t.1
  rw [sumar,h,(ceros ..).1,←h]
  exact v

theorem subida (t : Camino K R E n b) : ¬Dentro n R K :=
  libre ⟨b,t.1⟩ t.2.1

end CodexBAvocetasLaSubidaYLaBajadaElegidas
#print axioms CodexBAvocetasLaSubidaYLaBajadaElegidas.realiza
#print axioms CodexBAvocetasLaSubidaYLaBajadaElegidas.altura
#print axioms CodexBAvocetasLaSubidaYLaBajadaElegidas.subida
