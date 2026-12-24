import CodexBAvocetasLaMitadDeCadaPrefijo

/- Codex B · R1205 · Avocetas. Al reservar suficientes posiciones en un mismo prefijo hay una columna que no reúne ninguna de las seis parejas hasta Q. -/
namespace CodexBAvocetasUnaSeparacionDentroDelBloque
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

theorem bastantes (r Q : ℕ) : 16≤claves Q (r+4) := by
  unfold claves
  have e : 0<(2*Q+1)*(r+4) := by positivity
  rw [mul_assoc (4*4) (2*Q+1)]
  omega

theorem encuentra (p : u<2^r) (v : claves Q (r+4)<2^t)
    (h : 2^Q≤6^b) :
    ∃j, 0<j ∧ j<2^(b+(1+t)) ∧
    Separadas (r+(b+(1+t))) (u*2^(b+(1+t))+j) Q := by
  have l := (bastantes r Q).trans v.le
  have y : ∀m∈zona u t, Rango (2^(r+1+t)) (r+4) m :=
    fun _ z=>orden l p z
  obtain ⟨F,s,tam,a⟩ := comunes b Q (by omega : 0<r+4) y
  have k : 0<(zona u t \ F).card := by
    rw [card_sdiff_of_subset s,largo]
    omega
  obtain ⟨m,e⟩ := card_pos.mp k
  obtain ⟨c,f⟩ := mem_sdiff.mp e
  obtain ⟨j,jp,jb,i⟩ := posicion b c
  have w := a m c f 1 (by exact (show 0<2^b by positivity)) (by rw [extremo];exact h)
  rw [i,show b+(r+1+t)=r+(b+(1+t)) by omega] at w
  exact ⟨j,jp,jb,w⟩

def admite (d Q i : ℕ) := ¬Separadas d i Q

theorem necesario (p : u<2^r)
    (v : claves Q (r+4)<2^t) (g : ∀j, 0<j → j<2^k → admite (r+k) Q (u*2^k+j)) :
    6^k<6^(1+t)*2^Q := by
  by_contra! h
  have a : 6^(1+t)≤6^k := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^Q)).trans h
  have c : 1+t≤k := le_of_not_gt fun w=>a.not_gt (Nat.pow_lt_pow_right (by decide) w)
  obtain ⟨b,rfl⟩ : ∃b, k=b+(1+t) := ⟨k-(1+t),by omega⟩
  rw [add_comm b,pow_add 6 (1+t)] at h
  have y : 2^Q≤6^b := Nat.le_of_mul_le_mul_left h (by positivity)
  obtain ⟨j,l,e,w⟩ := encuentra p v y
  exact (g j l e) w

end CodexBAvocetasUnaSeparacionDentroDelBloque
#print axioms CodexBAvocetasUnaSeparacionDentroDelBloque.bastantes
#print axioms CodexBAvocetasUnaSeparacionDentroDelBloque.encuentra
#print axioms CodexBAvocetasUnaSeparacionDentroDelBloque.necesario
