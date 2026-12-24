import CodexBAvocetasSepararLaPendienteDelPolinomio

/- Codex B · R1209 · Avocetas. Toda pendiente b/a con 2^b menor que 6^a deja de ser posible para cubrir con alguna pareja un prefijo de longitud acotada. -/
namespace CodexBAvocetasLasPendientesPorDebajoDeSeis
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasTrasladarLaParejaAlta (Alta baja)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasParejas (Empareja falla)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma)
open CodexBAvocetasDecision (encuentro)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj)
open IgualdadIdentitaria (Identicos Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnBloqueAlineadoEnCadaAltura (Lleno dentro alineado)
open CodexBAvocetasEnCadaPrefijoHayExcepciones (Juntas acotado)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBAvocetasTrasladarLaParejaAlta (columna)
open CodexBAvocetasUnSoloPrefijoDeLongitudAcotada (Bloque ninguno)
open CodexBAvocetasLaLecturaDeLasColumnas (Lector lee Pasa ultimo junta primero)
variable (A₀ : Lector N)
open CodexBAvocetasDosConjuntosDeEstados (entrada salida llega segura completo)
open CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida (periodo)
open CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura (obliga)
open CodexBAvocetasLosEstadosDeLasExcepciones (Fiel simple imposibilidad criterio)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasDosMapasParaElMismoCriterio (Exacto)
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasLasDosEscalasDelReflejo (escala)
open CodexBAvocetasLosLimitesDeCadaRazon (Rango)
open CodexBAvocetasContarLosBloques (claves)
open CodexBAvocetasLasSeisParejasAisladas (Separadas comunes)
open CodexBAvocetasLaMitadDeCadaPrefijo (zona largo orden posicion extremo)
open CodexBAvocetasUnaSeparacionDentroDelBloque (bastantes admite necesario)
open CodexBAvocetasElCosteDeUnBloqueCompleto (coste margen grande)
open CodexBAvocetasElPolinomioFrenteAlExponencial (sexto)
open CodexBAvocetasLoQueDebeCubrirUnLector (Cubre cubre uniforme)
open CodexBAvocetasSepararLaPendienteDelPolinomio (ancho inferior cota absorbe)

theorem suficiente (p : 0<a) (v : 2^(b+1)≤6^a) (l : 2*a*ancho B b≤d)
    (h : Bloque (admite d Q) d B) : b*d<a*Q := by
  by_contra! g
  let n := d/(2*a)
  have s : 0<2*a := by positivity
  have u : ancho B b≤n := (Nat.le_div_iff_mul_le s).mpr (by rwa [mul_comm])
  have c : d<2*a*(n+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul s).mp (Nat.lt_succ_self _)
  have r : 2*a*n≤d := Nat.mul_div_le d _
  exact (grande h).not_ge ((absorbe u (cota p c g)).trans (inferior v r))

theorem binomio (x m : ℕ) : (x+m)*x^m≤x*(x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = ((x+m)*x+x)*x^m := by rw [pow_succ];ring
      _ ≤ ((x+m)*x+(x+m))*x^m := Nat.mul_le_mul_right _ (by omega)
      _ = (x+m)*x^m*(x+1) := by ring
      _ ≤ x*(x+1)^m*(x+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

theorem doble (p : 0<x) (v : x<y) : x^x*2≤y^x := by
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = (x+x)*x^x := by ring
    _ ≤ x*(x+1)^x := binomio _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)

theorem multiplo (v : 2^b<6^a) : 2^(b*2^b+1)≤6^(a*2^b) := by
  rw [pow_succ,pow_mul,pow_mul]
  exact doble (by positivity) v

theorem todas (p : 0<a) (v : 2^b<6^a) (B : ℕ) : ∃H, ∀d≥H, ∀Q,
    Bloque (admite d Q) d B → b*d<a*Q := by
  refine ⟨2*(a*2^b)*ancho B (b*2^b),fun d l Q h=>?_⟩
  have t := suficiente (by positivity) (multiplo v) l h
  rw [mul_right_comm b,mul_right_comm a] at t
  exact Nat.lt_of_mul_lt_mul_right t

end CodexBAvocetasLasPendientesPorDebajoDeSeis
#print axioms CodexBAvocetasLasPendientesPorDebajoDeSeis.suficiente
#print axioms CodexBAvocetasLasPendientesPorDebajoDeSeis.binomio
#print axioms CodexBAvocetasLasPendientesPorDebajoDeSeis.doble
#print axioms CodexBAvocetasLasPendientesPorDebajoDeSeis.multiplo
#print axioms CodexBAvocetasLasPendientesPorDebajoDeSeis.todas
