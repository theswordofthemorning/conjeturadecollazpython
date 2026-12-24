import CodexBTresRelojesSobreUnaSolaRuta

/- Codex B · R617. Una ruta con cerca de cuatro tercios de n pasos impares conserva margen para cada tramo final de la misma ruta. -/
namespace CodexBTodosLosCortesCabenEnLaOctava
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBTrazo (Trazo junta)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBElSaldoDeImparesAlLlegarAUno (altura saldo traza cruce)
open CodexBLaDesigualdadDeDosRecorridos (intervalo)
open CodexBUnaMarcaQueBajaAlDuplicar (reloj)
open CodexBElErrorDependeDeLosPares (peso_le)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodosLosColoresBajoCadaPrefijo (coloca)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElRestoDeUnaRutaInversa (Ruta Cola cero siguiente)
open CodexBLaDemoraSobreElLogaritmo (bits precisa)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila fila resto)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
open CodexBLaPrimeraLlegadaTieneHorario (Primera Racha cinco llega unica)
open CodexBLaCifraDelCocienteDoblado (cabeza cifra limites margen paso)
open CodexBUnaFilaDePesoExactoParaCadaDestino (Fijo fijo fecha impares balance pone)
open CodexBTresRelojesSobreUnaSolaRuta (Marco Salto intermedio saltos usa)
open CodexBUnCilindroSinCrucesCortos (domina)
open CodexBSietePasosPorCadaTresImpares (inverso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem peso_pedido (M : ℕ) :
    ∃ v t, Ruta 5 v t ∧ M≤peso t v ∧ peso t v≤M+35 := by
  induction M with
  | zero => exact ⟨5,0,cero (by decide),by simp [peso]⟩
  | succ M ih =>
    obtain ⟨v,t,g,a,b⟩ := ih
    by_cases h : M<peso t v
    · exact ⟨v,t,g,h,by omega⟩
    obtain ⟨x,d,w,f⟩ := inverso g.unidad
    have r := f.2.2.1
    have l := f.2.2.2.2
    have e := f.2.1
    have z := peso_le x d
    rw [e.2] at z
    refine ⟨x,d+t,CodexBElRestoDeUnaRutaInversa.extiende g f,?_⟩
    rw [Cota.sumaPeso,e.1,e.2]
    omega

theorem tamanos (g : Ruta 5 v t) (a : i≤t) :
    12*bits (iterar i v)≤9*peso t v+455 := by
  have e : iterar (t-i) (iterar i v)=5 := by
    rw [←sumar,Nat.add_sub_of_le a,g.llega]
  have u := domina (iterar i v) (t-i)
  rw [e] at u
  have p : 0 < iterar i v := by
    by_contra! z
    rw [show iterar i v=0 by omega,mul_zero] at u
    omega
  have r := precisa p e
  have b := g.final i a
  have k := Cota.sumaPeso i (t-i) v
  rw [Nat.add_sub_of_le a] at k
  rw [show bits 5=2 by decide +kernel] at r
  omega

theorem todos (s H : ℕ) :
    ∃ B N, ∀ n≥N, ∃ v t, Ruta 5 v t ∧ Marco s H n v t ∧
      4*n≤3*peso t v+B := by
  let c := 4*(2*s+H+70)
  refine ⟨3*c+2,c,fun n a=>?_⟩
  obtain ⟨v,t,g,l,r⟩ := peso_pedido (4*n/3-c)
  refine ⟨v,t,g,⟨g.unidad,g.llega,fun i h=>?_⟩,by omega⟩
  have u := domina (iterar i v) (t-i)
  rw [←sumar,Nat.add_sub_of_le h,g.llega] at u
  have p : 0 < iterar i v := by
    by_contra! z
    rw [show iterar i v=0 by omega,mul_zero] at u
    omega
  have m := margen s p
  have b := tamanos g h
  unfold c at *
  omega

end CodexBTodosLosCortesCabenEnLaOctava
#print axioms CodexBTodosLosCortesCabenEnLaOctava.peso_pedido
#print axioms CodexBTodosLosCortesCabenEnLaOctava.tamanos
#print axioms CodexBTodosLosCortesCabenEnLaOctava.todos
