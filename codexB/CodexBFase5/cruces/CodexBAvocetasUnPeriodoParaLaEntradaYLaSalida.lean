import CodexBAvocetasDosConjuntosDeEstados

/- Codex B · R1200 · Avocetas. Para un lector con N estados, los dos conjuntos conjuntamente tienen un período que empieza antes de la fecha 4^N. -/
namespace CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida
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

def marca (t : ℕ) := (entrada A₀ t,salida A₀ t)

theorem siguiente (h : marca A₀ a=marca A₀ b) : marca A₀ (a+1)=marca A₀ (b+1) := by
  unfold marca
  have l : entrada A₀ a=entrada A₀ b := congrArg Prod.fst h
  have v : salida A₀ a=salida A₀ b := congrArg Prod.snd h
  apply Prod.ext
  · exact Set.ext fun x=>by simp only [llega,l]
  exact Set.ext fun x=>by simp only [segura,v]

theorem despues (h : marca A₀ a=marca A₀ b) (k : ℕ) :
    marca A₀ (a+k)=marca A₀ (b+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact siguiente A₀ ih

theorem vuelve :
    ∃a b, a<b ∧ b≤4^N ∧ marca A₀ a=marca A₀ b := by
  have c : Fintype.card (Set (Fin N) × Set (Fin N))=4^N := by
    rw [Fintype.card_prod,Fintype.card_set,Fintype.card_fin,←mul_pow]
    rfl
  obtain ⟨i,j,h,g⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (4^N+1)=>marca A₀ i.val) (by rw [Fintype.card_fin,c];omega)
  change marca A₀ i.val=marca A₀ j.val at g
  rcases lt_or_gt_of_ne h with l|l
  · exact ⟨i.val,j.val,l,by omega,g⟩
  exact ⟨j.val,i.val,l,by omega,g.symm⟩

theorem periodo : ∃a c, 0<c ∧ a+c≤4^N ∧ ∀t≥a,
    entrada A₀ (t+c)=entrada A₀ t ∧ salida A₀ (t+c)=salida A₀ t := by
  obtain ⟨a,b,l,s,h⟩ := vuelve A₀
  refine ⟨a,b-a,by omega,by omega,fun t v=>?_⟩
  have d := despues A₀ h (t-a)
  rw [show a+(t-a)=t by omega,show b+(t-a)=t+(b-a) by omega] at d
  exact ⟨congrArg Prod.fst d.symm,congrArg Prod.snd d.symm⟩

end CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida
#print axioms CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida.siguiente
#print axioms CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida.despues
#print axioms CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida.vuelve
#print axioms CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida.periodo
