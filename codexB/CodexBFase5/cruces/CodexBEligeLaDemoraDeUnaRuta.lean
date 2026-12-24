import CodexBLaDemoraSobreElLogaritmo

/- Codex B · R608. Cada exceso deseado de tiempo se puede alcanzar con error menor que setenta y con margen de cifras para el prefijo. -/
namespace CodexBEligeLaDemoraDeUnaRuta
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem pide (p : u%3≠0) (h : ℕ) :
    ∃ v t, Ruta u v t ∧ h≤demora u v t ∧ demora u v t<h+70 := by
  induction h with
  | zero => exact ⟨u,0,cero p,by simp [demora]⟩
  | succ h ih =>
    obtain ⟨v,t,g,l,r⟩ := ih
    by_cases b : h<demora u v t
    · exact ⟨v,t,g,b,by omega⟩
    obtain ⟨x,n,f,s,z⟩ := sube (by omega) g
    exact ⟨x,n,f,by omega⟩

theorem margen (p : u%3≠0) (M : ℕ) :
    ∃ N, ∀ n≥N, ∀ h≤2*n, ∃ v t, Ruta u v t ∧
      bits v+M≤n ∧ h≤demora u v t ∧ demora u v t<h+70 := by
  refine ⟨19*M+19*bits u+657,fun n l h t=>?_⟩
  obtain ⟨v,k,g,a,b⟩ := pide p h
  have z := cabe g
  exact ⟨v,k,g,by omega,a,b⟩

theorem calendario (p : u%3≠0) (g : Ruta u v t) :
    demora u v t+bits v=t+bits u ∧ demora u v t≤2*t := by
  have u1 := g.unidad
  have r := avance (by omega : 0<v) (by omega) g.llega
  unfold demora
  omega

theorem cola (g : Ruta u v t) (i : ℕ) (a : i≤t) :
    3*(t-i)≤7*(peso t v-peso i v)+105 := by
  have h := g.final i a
  have f := Cota.sumaPeso i (t-i) v
  rw [Nat.add_sub_of_le a] at f
  omega

end CodexBEligeLaDemoraDeUnaRuta
#print axioms CodexBEligeLaDemoraDeUnaRuta.pide
#print axioms CodexBEligeLaDemoraDeUnaRuta.margen
#print axioms CodexBEligeLaDemoraDeUnaRuta.calendario
#print axioms CodexBEligeLaDemoraDeUnaRuta.cola
