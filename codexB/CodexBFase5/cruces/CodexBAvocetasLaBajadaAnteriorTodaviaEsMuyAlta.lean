import CodexBAvocetasLaEntradaDesdeOtraSubida

/- Codex B · R1551 · Avocetas. Con un reloj rival de a lo sumo k pasos ninguna visita en la bajada anterior a la elegida puede proceder de un origen menor. -/
namespace CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta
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

theorem alto (a : Ajuste R k e) (w : s<e)
    (u : n+1=2^R*b) (h : 2^s*y+1=3^R*b) :
    3^k*(n+1)<2^k*(y+1) := by
  have p : 0<b := by
    by_contra! v
    rw [show b=0 by omega,mul_zero] at u
    omega
  have g : 3^R*b≤2^s*(y+1) := by
    rw [Nat.mul_succ]
    have r : 0<2^s := by positivity
    omega
  refine Nat.lt_of_mul_lt_mul_left (show 2^s*(3^k*(n+1))<2^s*(2^k*(y+1)) from ?_)
  calc
    _ = (3^k*2^R*2^s)*b := by rw [u];ring
    _ < (2^k*3^R)*b := Nat.mul_lt_mul_of_pos_right (previo a w) p
    _ ≤ _ := by rw [mul_assoc,mul_left_comm (2^s)];exact Nat.mul_le_mul_left _ g

theorem anterior (t : Camino K R E n b) (a : Ajuste R k e)
    (h : e≤E) (w : s<e) (l : j≤k) : ¬Cita n (R+s) j := by
  rintro ⟨x,r,c⟩
  have q := alto a w t.1 (altura t (w.le.trans h))
  have p := antes (x:=x) l
  rw [c] at p
  exact q.not_ge (p.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ r.le)))

end CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta
#print axioms CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta.alto
#print axioms CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta.anterior
