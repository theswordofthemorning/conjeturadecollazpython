import CodexBElPesoEnteroYDosFechasVecinas

/- Codex B · R619. Permitir cualquiera de dos octavas consecutivas elimina el error en la primera fecha. -/
namespace CodexBUnPasoDeErrorSeAbsorbeEnLaEscala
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
open CodexBTodosLosCortesCabenEnLaOctava (todos)
open CodexBElPesoEnteroYDosFechasVecinas (baja alta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem inferior (f : Marco s (H+1) (n+1) v t) : Marco s H n v t :=
  ⟨f.1,f.2.1,fun i a=>by have b := f.2.2 _ a;omega⟩

theorem amplia (f : Fijo L s H) : Fijo L s (H+1) :=
  fun x a m b=>f x a m (by omega)

theorem exacta (L : ℕ) : ∃ C N, ∀ n≥N, ∀ k, n+C≤k → 9*k+C≤28*n →
    ∃ x W, Racha 1 L n x k W ∨ Racha 1 L (n+1) x k W := by
  obtain ⟨s,H,_,f⟩ := fijo L
  obtain ⟨B,N,e⟩ := todos s (H+1)
  refine ⟨2*s+5+5*B,N,fun n p k g h=>?_⟩
  obtain ⟨v,t,r,b,o⟩ := e (n+1) (by omega)
  have a := (baja s (n+1)).1
  have u := (alta o r s).1
  obtain ⟨y,m,z,l,q⟩ := intermedio (by decide) (saltos s (n+1)).1 b
    (by omega : fecha s (n+1) 5 0≤(k:ℤ)) (by omega)
  by_cases j : (k:ℤ)=fecha s (n+1) y m
  · obtain ⟨x,D,W,c,_,w⟩ := usa (amplia f) z
    exact ⟨x,W,Or.inr (by rwa [show k=D by omega])⟩
  obtain ⟨x,D,W,c,_,w⟩ := usa f (inferior z)
  unfold fecha at *
  exact ⟨x,W,Or.inl (by rwa [show k=D by omega])⟩

end CodexBUnPasoDeErrorSeAbsorbeEnLaEscala
#print axioms CodexBUnPasoDeErrorSeAbsorbeEnLaEscala.inferior
#print axioms CodexBUnPasoDeErrorSeAbsorbeEnLaEscala.amplia
#print axioms CodexBUnPasoDeErrorSeAbsorbeEnLaEscala.exacta
