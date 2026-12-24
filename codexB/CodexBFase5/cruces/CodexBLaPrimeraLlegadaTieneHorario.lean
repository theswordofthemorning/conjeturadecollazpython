import CodexBElRelojDesdeUnoHastaTres

/- Codex B · R613. La elección del tiempo se puede hacer para la primera llegada a uno de todo un intervalo. -/
namespace CodexBLaPrimeraLlegadaTieneHorario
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
open CodexBLaPruebaDeUnBloqueInverso (Bloque HayBloque prueba prueba_bien)
open CodexBSietePasosPorCadaTresImpares (inverso)
open CodexBElRestoDeUnaRutaInversa (Cola Ruta cero prefijo extiende siguiente)
open CodexBUnCilindroSinCrucesCortos (domina)
open CodexBLaDemoraSobreElLogaritmo (bits demora avance precisa cabe sube)
open CodexBEligeLaDemoraDeUnaRuta (pide margen calendario)
open CodexBUnPrefijoCortoParaRegularLaEscala (Corte hay acerca)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas dentro)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila dobles interior resto fila)
open CodexBUnNumeroFijoDeImparesParaTodoDestino (Desde universal)
open CodexBElRelojDesdeUnoHastaTres (CercaDe Ajustada Todos ajusta une horario)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Primera (x d : ℕ) := iterar d x=1 ∧ ∀ j<d, iterar j x≠1

theorem desde_cinco (e : iterar d x=5) : Primera x (d+4) := by
  refine ⟨by rw [sumar,e];decide +kernel,fun j b t=>?_⟩
  rcases le_total j d with l|l
  · obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le l
    rw [h,sumar,t] at e
    have k := CodexBTodaEntradaAUnaEsUnaUveReal.pequena r
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [sumar,e] at t
  have h : r≤3 := by omega
  interval_cases r <;> revert t <;> decide +kernel

theorem cinco (r : Trazo d w x 5) :
    Primera x (d+4) ∧ peso (d+4) x=w+1 := by
  refine ⟨desde_cinco r.1,?_⟩
  rw [Cota.sumaPeso,r.1,r.2]
  exact congrArg (fun z=>w+z) (by decide +kernel : peso 4 5=1)

def Racha (p L n x D W : ℕ) := ∀ i≤L,
  Ventana p n (x+i) ∧ Primera (x+i) D ∧ peso D (x+i)=W

theorem horas (p L : ℕ) :
    ∃ C N, ∀ n≥N, ∀ k, n≤k → k≤3*n →
      ∃ x D W, k≤D+C ∧ D≤k+C ∧ Racha p L n x D W := by
  obtain ⟨C,N,e⟩ := horario (by decide : 5%3≠0) p L
  refine ⟨C+4,N,fun n a k l b=>?_⟩
  obtain ⟨x,D,W,f,g,t⟩ := e n a k l b
  exact ⟨x,D+4,W+1,by omega,by omega,fun i j=>⟨(t i j).1,cinco (t i j).2⟩⟩

theorem llega (h : Primera x d) : LlegaA1 x :=
  (llega_a_1_iff _).mpr ((shortcut ..).mpr ⟨d,0,by rw [h.1,iterar]⟩)

theorem unica (f : Primera x d) (g : Primera x k) : d=k :=
  le_antisymm (le_of_not_gt (fun l=>f.2 _ l g.1)) (le_of_not_gt (fun l=>g.2 _ l f.1))

end CodexBLaPrimeraLlegadaTieneHorario
#print axioms CodexBLaPrimeraLlegadaTieneHorario.desde_cinco
#print axioms CodexBLaPrimeraLlegadaTieneHorario.cinco
#print axioms CodexBLaPrimeraLlegadaTieneHorario.horas
#print axioms CodexBLaPrimeraLlegadaTieneHorario.llega
#print axioms CodexBLaPrimeraLlegadaTieneHorario.unica
