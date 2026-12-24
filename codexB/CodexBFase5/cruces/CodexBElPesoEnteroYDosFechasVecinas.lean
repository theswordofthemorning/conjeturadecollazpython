import CodexBTodosLosCortesCabenEnLaOctava

/- Codex B · R618. En un intervalo de potencias consecutivas de dos se elige el peso sin error y el tiempo con un error de a lo sumo un paso. -/
namespace CodexBElPesoEnteroYDosFechasVecinas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem baja (s n : ℕ) :
    fecha s n 5 0≤(n:ℤ)+2*s+4 ∧ impares s 5 0=(s:ℤ)+1 := by
  unfold fecha impares
  rw [peso]
  omega

theorem alta (h : 4*n≤3*peso t v+B) (g : Ruta 5 v t) (s : ℕ) :
    28*(n:ℤ)≤9*fecha s n v t+5*B ∧ 4*(n:ℤ)≤3*impares s v t+B := by
  have a := g.unidad
  have r := precisa (by omega : 0<v) g.llega
  rw [show bits 5=2 by decide +kernel] at r
  have e := margen s (by omega : 0<v)
  unfold fecha impares
  omega

theorem por_fecha (f : Fijo L s H) (h : Marco s H n v t)
    (a : fecha s n 5 0≤(k:ℤ)) (b : (k:ℤ)≤fecha s n v t) :
    ∃ x D W, (D=k ∨ D=k+1) ∧ Racha 1 L n x D W := by
  obtain ⟨y,m,e,l,r⟩ := intermedio (by decide) (saltos s n).1 h a b
  obtain ⟨x,D,W,c,_,p⟩ := usa f e
  exact ⟨x,D,W,by omega,p⟩

theorem por_peso (f : Fijo L s H) (h : Marco s H n v t)
    (a : impares s 5 0≤(w:ℤ)) (b : (w:ℤ) ≤ impares s v t) :
    ∃ x D, Racha 1 L n x D w := by
  obtain ⟨y,m,e,l,r⟩ := intermedio (by decide) (saltos s n).2.1 h a b
  obtain ⟨x,D,W,_,c,p⟩ := usa f e
  exact ⟨x,D,by rwa [show w=W by omega]⟩

theorem dos (L : ℕ) : ∃ C N, ∀ n≥N,
    (∀ k, n+C≤k → 9*k+C≤28*n →
      ∃ x D W, (D=k ∨ D=k+1) ∧ Racha 1 L n x D W) ∧
    (∀ w, C≤w → 3*w+C≤4*n → ∃ x D, Racha 1 L n x D w) := by
  obtain ⟨s,H,_,f⟩ := fijo L
  obtain ⟨B,N,e⟩ := todos s H
  refine ⟨2*s+4+5*B,N,fun n p=>?_⟩
  obtain ⟨v,t,g,r,z⟩ := e _ p
  have l := baja s n
  have u := alta z g s
  exact ⟨fun _ a b=>por_fecha f r (by omega) (by omega),
    fun _ a b=>por_peso f r (by omega) (by omega)⟩

end CodexBElPesoEnteroYDosFechasVecinas
#print axioms CodexBElPesoEnteroYDosFechasVecinas.baja
#print axioms CodexBElPesoEnteroYDosFechasVecinas.alta
#print axioms CodexBElPesoEnteroYDosFechasVecinas.por_fecha
#print axioms CodexBElPesoEnteroYDosFechasVecinas.por_peso
#print axioms CodexBElPesoEnteroYDosFechasVecinas.dos
