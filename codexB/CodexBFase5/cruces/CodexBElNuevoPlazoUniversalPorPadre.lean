import CodexBFilasCompletasALaFechaElegida
import CodexBComunes18

/- Codex B · R628. Para ampliar un peso universal basta agregar el mínimo entre cuatro pasos por impar y el reloj de siete tercios. -/
namespace CodexBElNuevoPlazoUniversalPorPadre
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
open CodexBLaPruebaDeUnBloqueInverso (Bloque HayBloque)
open CodexBSietePasosPorCadaTresImpares (inverso)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila dobles fila resto)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
open CodexBLaPrimeraLlegadaTieneHorario (Primera Racha llega unica)
open CodexBLaDemoraSobreElLogaritmo (bits precisa)
open CodexBUnErrorAbsolutoAlRetroceder (Acotado simple compone coste cuarto guarda)
open CodexBAjustarLaDuracionDelBloqueInverso (ultimo rellena)
open CodexBUnDestinoExactoEnSieteTercios (exacto)
open CodexBElMismoMargenParaBloquesEnteros (Lote Uniforme uniforme)
open CodexBLaColaDePotenciasDeDos (PrimeraConPeso Calendario levanta)
open CodexBDosRelojesExactosYLaPosicionDeLaRacha (techo Localizada exactos precision)
open CodexBAlturaGarner (clasico mitades cuenta)
open CodexBUveReal (atajo)
open IgualdadIdentitaria (camino camino_mas_uno paso_impar)
open CodexBElUmbralLinealDeLasRachasDeGarner (clasica)
open CodexBRelojMixto (Universal)
open CodexBVentanaTernaria (largo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def extra (n : ℕ) := min (4*n) (techo n 35)

theorem agrega (g : y%3≠0) (n : ℕ) :
    ∃ x, x%3≠0 ∧ Trazo (extra n) n x y := by
  rcases le_total (4*n) (techo n 35) with h|h
  · rw [extra,min_eq_left h]
    exact CodexBRelojMixto.agrega g n
  rw [extra,min_eq_right h]
  obtain ⟨x,f,t⟩ := exacto g (by unfold techo;omega : 7*n+105≤3*techo n 35)
  exact ⟨x,f,t.1⟩

theorem extiende (b : ∀ t≥a, Universal J K t w) (p : a+extra n≤d) :
    Universal J K d (w+n) := by
  intro r l y h
  obtain ⟨x,g,t⟩ := agrega h n
  obtain ⟨z,u,f,q⟩ := b (d-extra n) (by omega) r l x g
  have e := junta q t
  rw [Nat.sub_add_cancel (by omega : extra n≤d)] at e
  exact ⟨z,u,f,e⟩

theorem todos (h : J+largo (K+J)+extra n≤d) : Universal J K d (J+1+n) := by
  refine extiende (a:=J+largo (K+J)) (fun t e=>?_) h
  simpa using CodexBRelojMixto.suficiente (n:=0) (J:=J) (K:=K) (d:=t) (by omega)

theorem padres (h : 238977+extra n≤d) : Universal 16 2 d (18+n) :=
  extiende (fun _ e=>CodexBComunes18.dieciocho e) h

theorem mejora (p : 22≤n) : extra n<4*n := by
  unfold extra techo
  omega

end CodexBElNuevoPlazoUniversalPorPadre
#print axioms CodexBElNuevoPlazoUniversalPorPadre.agrega
#print axioms CodexBElNuevoPlazoUniversalPorPadre.extiende
#print axioms CodexBElNuevoPlazoUniversalPorPadre.todos
#print axioms CodexBElNuevoPlazoUniversalPorPadre.padres
#print axioms CodexBElNuevoPlazoUniversalPorPadre.mejora
