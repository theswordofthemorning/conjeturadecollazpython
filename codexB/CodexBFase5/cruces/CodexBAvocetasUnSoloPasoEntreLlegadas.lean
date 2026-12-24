import CodexBAvocetasElErrorAntesDelCorte

/- Codex B · R1058 · Avocetas. La única visita de un paso va de la segunda llegada a la tercera y exige llegada inicial máxima. Las otras dos ramas deben ser los extremos. -/
namespace CodexBAvocetasUnSoloPasoEntreLlegadas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasDosRestosUnError (palabra)
open CodexBAvocetasLasDosPendientes (Cerca)
open CodexBAvocetasElDeterminantePequeno (det cota)
open CodexBAvocetasElErrorAntesDelCorte (Franja entre salto determinante)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)

theorem coef {M a b : ℕ} (l : 0<M) (g : M*b<M*a) (h : M*a≤M*b+M) : a=b+1 := by
  rw [←Nat.mul_succ] at h
  have := Nat.le_of_mul_le_mul_left h l
  have := Nat.lt_of_mul_lt_mul_left g
  omega

theorem uno (a : 0<y) (b : y<M) (v : s≤3)
    (h : T (y+M*r)=y+M*s) : y+1=M ∧ r=1 ∧ s=2 ∧ (y+M*r)%2=1 := by
  have l : 0<M := by omega
  rcases Nat.mod_two_eq_zero_or_one (y+M*r) with e|e
  · have f : y+M*r=2*(y+M*s) := by
      rw [←h,Salidas.T]
      simp [e]
      omega
    rw [mul_add,mul_left_comm 2 M] at f
    have := coef l (a:=r) (b:=2*s) (by omega) (by omega)
    rw [this,Nat.mul_succ] at f
    omega
  have f : 3*(y+M*r)+1=2*(y+M*s) := by
    rw [←h,Salidas.T]
    simp [e]
    omega
  rw [mul_add,mul_add,mul_left_comm 3 M,mul_left_comm 2 M] at f
  have g := coef l (a:=2*s) (b:=3*r) (by omega) (by omega)
  rw [g,Nat.mul_succ] at f
  exact ⟨by omega,by omega,by omega,e⟩

theorem caso (h : Caso d i p q r s n 1) (a : 0 < i) (b : i<2^d) :
    iterar d i+1=3^peso d i ∧ r=1 ∧ s=2 ∧ tramo d i 1=1 ∧
    (p=0 ∧ q=3 ∨ p=3 ∧ q=0) := by
  have e := destino h.corto
  rw [iterar,iterar] at e
  have w := h.reparto
  unfold Reparto at w
  obtain ⟨l,u,v,f⟩ := uno (positivo a d) (limite (show Firma d i (peso d i) (iterar d i)
    from ⟨b,rfl,rfl⟩)) (by omega : s≤3) e
  exact ⟨l,u,v,by rw [←total h.corto,peso,peso,fin,f],by omega⟩

end CodexBAvocetasUnSoloPasoEntreLlegadas
#print axioms CodexBAvocetasUnSoloPasoEntreLlegadas.coef
#print axioms CodexBAvocetasUnSoloPasoEntreLlegadas.uno
#print axioms CodexBAvocetasUnSoloPasoEntreLlegadas.caso
