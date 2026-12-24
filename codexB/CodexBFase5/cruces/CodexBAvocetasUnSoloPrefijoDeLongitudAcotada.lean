import CodexBAvocetasEnCadaPrefijoHayExcepciones

/- Codex B · R1197 · Avocetas. En el criterio binario basta un único bloque de tamaño relativo fijo, que puede cambiar de un piso al siguiente. -/
namespace CodexBAvocetasUnSoloPrefijoDeLongitudAcotada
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

def Bloque (P : ℕ → Prop) (d B : ℕ) :=
  ∃r≤B, ∃k, d=r+k ∧ Lleno (fun i=>0< i → P i) r k

theorem ninguno (g : ¬Collatz) (B : ℕ) :
    ∃H, ∀d≥H, ¬Bloque (Juntas d) d B := by
  obtain ⟨H,u⟩ := acotado g B 0
  refine ⟨H,fun d e=>?_⟩
  rintro ⟨r,v,k,w,a,b,c⟩
  obtain ⟨j,p,t,m⟩ := u d e r v k w a b
  exact m 0 le_rfl (c (j+0) t (by omega))

theorem pasa (h : Superior d) (B : ℕ) : Bloque (Juntas d) d B := by
  refine ⟨0,Nat.zero_le _,d,by simp,0,by decide,fun i l p=>?_⟩
  simp only [zero_mul,zero_add] at p ⊢
  simpa only [Juntas,mul_comm (2^d) 2,mul_comm (2^d) 3] using h i p l

theorem equivale (B : ℕ) :
    Collatz ↔ ∀H, ∃d≥H, Bloque (Juntas d) d B := by
  constructor
  · intro h H
    obtain ⟨d,e,r⟩ := CodexBAvocetasUnaParejaEnLugarDeDos.global.mp h H
    exact ⟨d,e,pasa r B⟩
  intro h
  by_contra g
  obtain ⟨H,n⟩ := ninguno g B
  obtain ⟨d,e,l⟩ := h H
  exact n d e l

end CodexBAvocetasUnSoloPrefijoDeLongitudAcotada
#print axioms CodexBAvocetasUnSoloPrefijoDeLongitudAcotada.ninguno
#print axioms CodexBAvocetasUnSoloPrefijoDeLongitudAcotada.pasa
#print axioms CodexBAvocetasUnSoloPrefijoDeLongitudAcotada.equivale
