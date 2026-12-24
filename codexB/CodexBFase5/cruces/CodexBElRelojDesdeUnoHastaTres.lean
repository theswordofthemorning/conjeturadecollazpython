import CodexBUnNumeroFijoDeImparesParaTodoDestino

/- Codex B · R612. A cada profundidad grande hay filas en cualquier prefijo para todos los tiempos entre una y tres veces esa profundidad, con un error uniforme. -/
namespace CodexBElRelojDesdeUnoHastaTres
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def CercaDe (n h C k : ℕ) := n+h≤k+C ∧ k≤n+h+C

structure Ajustada (p L n u h C x d w v t : ℕ) : Prop where
  ida : Fila p L n v x d w
  vuelta : Ruta u v t
  pesoInicial : w≤C
  demoraElegida : h≤demora u v t ∧ demora u v t<h+70
  tiempo : CercaDe n h C (d+t)

def Todos (p L u C n : ℕ) :=
  ∀ h≤2*n, ∃ x d w v t, Ajustada p L n u h C x d w v t

theorem ajusta (r : u%3≠0) (p L : ℕ) :
    ∃ C N, ∀ n≥N, Todos p L u C n := by
  obtain ⟨B,a⟩ := universal p L
  obtain ⟨N,f⟩ := margen r B
  refine ⟨B+bits u+70,N,fun n l h g=>?_⟩
  obtain ⟨v,t,s,b,z⟩ := f n l h g
  obtain ⟨x,d,w,q,e,o⟩ := a v s.unidad n b
  have m := calendario r s
  exact ⟨x,d,w,v,t,q,s,by omega,z,by unfold CercaDe;omega⟩

theorem une (f : Ajustada p L n u h C x d w v t) (l : i≤L) :
    Ventana p n (x+i) ∧ Trazo (d+t) (w+peso t v) (x+i) u := by
  obtain ⟨a,b⟩ := f.ida _ l
  exact ⟨a,junta b ⟨f.vuelta.llega,rfl⟩⟩

theorem horario (r : u%3≠0) (p L : ℕ) :
    ∃ C N, ∀ n≥N, ∀ k, n≤k → k≤3*n →
      ∃ x D W, k≤D+C ∧ D≤k+C ∧ Fila p L n u x D W := by
  obtain ⟨C,N,e⟩ := ajusta r p L
  refine ⟨C,N,fun n a k l b=>?_⟩
  obtain ⟨x,d,w,v,t,f⟩ := e n a (k-n) (by omega)
  have z := f.tiempo
  unfold CercaDe at z
  exact ⟨x,d+t,w+peso t v,by omega,by omega,fun _ j=>une f j⟩

end CodexBElRelojDesdeUnoHastaTres
#print axioms CodexBElRelojDesdeUnoHastaTres.ajusta
#print axioms CodexBElRelojDesdeUnoHastaTres.une
#print axioms CodexBElRelojDesdeUnoHastaTres.horario
