import CodexBSietePasosPorCadaTresImpares

/- Codex B · R606. Tras unir los bloques la proporción 3/7 se mantiene con pérdida acotada en cada tramo final. -/
namespace CodexBElRestoDeUnaRutaInversa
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Cola (v t : ℕ) := ∀ i≤t, 3*(t-i)≤7*peso (t-i) (iterar i v)+105

structure Ruta (u v t : ℕ) : Prop where
  unidad : v%3≠0
  llega : iterar t v=u
  total : 3*t≤7*peso t v
  final : Cola v t

theorem cero (h : u%3≠0) : Ruta u u 0 := by
  exact ⟨h,by rw [iterar],by omega,fun _ _=>by omega⟩

theorem prefijo (a : i≤d) (x n : ℕ) :
    peso n (iterar d x)≤peso (d+n-i) (iterar i x) := by
  rw [show d+n-i=d-i+n by omega,Cota.sumaPeso,←sumar,Nat.add_sub_of_le a]
  omega

theorem extiende (t0 : Ruta u v t) (b : Bloque x v d w) : Ruta u x (d+t) := by
  obtain ⟨h,⟨p,q⟩,_,a,m⟩ := b
  refine ⟨h,by rw [sumar,p,t0.llega],?_,?_⟩
  · rw [Cota.sumaPeso,p,q]
    have o := t0.total
    omega
  intro i l
  rcases le_total i d with j|j
  · have r := prefijo j x t
    rw [p] at r
    have g := t0.total
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le j
  rw [Nat.add_sub_add_left,sumar,p]
  exact t0.final k (by omega)

theorem siguiente (g : Ruta u v t) :
    ∃ x d, 0<d ∧ d≤35 ∧ iterar d x=v ∧ Ruta u x (d+t) := by
  obtain ⟨x,d,w,b⟩ := inverso g.unidad
  refine ⟨x,d,?_,b.2.2.2.2,b.2.1.1,extiende g b⟩
  have z := peso_le x d
  rw [b.2.1.2] at z
  exact b.2.2.1.trans_le z

end CodexBElRestoDeUnaRutaInversa
#print axioms CodexBElRestoDeUnaRutaInversa.cero
#print axioms CodexBElRestoDeUnaRutaInversa.prefijo
#print axioms CodexBElRestoDeUnaRutaInversa.extiende
#print axioms CodexBElRestoDeUnaRutaInversa.siguiente
