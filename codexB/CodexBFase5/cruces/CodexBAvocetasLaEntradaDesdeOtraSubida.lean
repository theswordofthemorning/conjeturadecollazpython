import CodexBAvocetasLaSubidaYLaBajadaElegidas

/- Codex B · R1550 · Avocetas. En cada bajada seleccionada existe un origen menor que llega por una racha de pasos impares a la misma visita. -/
namespace CodexBAvocetasLaEntradaDesdeOtraSubida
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

theorem divisible (a : k≤R) (l : 2^e≡1 [MOD 3^k])
    (u : 2^e*y+1=3^R*b) : 3^k∣y+1 := by
  have v : 3^k∣2^e*y+1 := by
    rw [u]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ a) b
  have t := (l.mul_right y).add_right 1
  rw [one_mul] at t
  exact Nat.modEq_zero_iff_dvd.mp (t.symm.trans (Nat.modEq_zero_iff_dvd.mpr v))

theorem chico (a : Ajuste R k e) (l : 2^(k+e)<b)
    (u : n+1=2^R*b) (h : 2^e*y+1=3^R*b) :
    2^k*(y+1)<3^k*(n+1) := by
  have f := Nat.mul_le_mul_right b (show 2^k*3^R+1≤3^k*2^R*2^e from a.2.1)
  rw [Nat.succ_mul] at f
  refine Nat.lt_of_mul_lt_mul_left (show 2^e*(2^k*(y+1))<2^e*(3^k*(n+1)) from ?_)
  calc
    _ ≤ (2^k*3^R)*b+2^(k+e) := by
      rw [pow_add,mul_assoc (2^k) (3^R),←h]
      exact (Nat.le_add_right _ (2^k)).trans_eq (by ring)
    _ < (2^k*3^R)*b+b := Nat.add_lt_add_left l _
    _ ≤ _ := by rw [u];convert f using 1;ring

theorem socio (t : Camino K R E n b) (a : Ajuste R k e)
    (l : 2^e≡1 [MOD 3^k]) (h : e≤E) (v : 2^(k+e)<b) :
    Cita n (R+e) k := by
  obtain ⟨z,q⟩ := divisible a.1.le l (altura t h)
  have c := chico a v t.1 (altura t h)
  have p : 0<z := by
    by_contra! g
    rw [show z=0 by omega,mul_zero] at q
    omega
  rw [q,mul_left_comm] at c
  have u := Nat.lt_of_mul_lt_mul_left c
  have r : 0<2^k*z := by positivity
  have w := salida (d:=k) (b:=z) (n:=2^k*z-1) (Nat.sub_add_cancel r)
  exact ⟨2^k*z-1,by omega,by omega⟩

end CodexBAvocetasLaEntradaDesdeOtraSubida
#print axioms CodexBAvocetasLaEntradaDesdeOtraSubida.divisible
#print axioms CodexBAvocetasLaEntradaDesdeOtraSubida.chico
#print axioms CodexBAvocetasLaEntradaDesdeOtraSubida.socio
