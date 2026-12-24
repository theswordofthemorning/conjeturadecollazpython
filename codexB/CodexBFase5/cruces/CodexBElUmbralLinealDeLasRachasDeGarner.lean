import CodexBDosRelojesExactosYLaPosicionDeLaRacha
import CodexBAlturaGarner

/- Codex B · R626. Para tener a la vez d mitades y altura ordinaria d más w, el umbral para d crece a lo sumo como siete tercios de w. -/
namespace CodexBElUmbralLinealDeLasRachasDeGarner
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem antes (a : i<d+peso d x) (e : camino i x=1) :
    ∃ j<d, iterar j x=1 := by
  induction d with
  | zero => rw [peso] at a;omega
  | succ d ih =>
    by_cases b : i<d+peso d x
    · obtain ⟨j,l,h⟩ := ih b
      exact ⟨j,by omega,h⟩
    by_cases b1 : i=d+peso d x
    · rw [b1,atajo] at e
      exact ⟨d,by omega,e⟩
    rw [CodexBImparesDistintos.peso_uno] at a
    rw [show i=d+peso d x+1 by omega,camino_mas_uno,atajo,
      paso_impar (by omega : iterar d x%2=1)] at e
    omega

theorem clasica (h : PrimeraConPeso w d x) :
    CodexBAlturaGarner.altura x (d+w) ∧ mitades x (d+w)=d := by
  rw [←h.2]
  refine ⟨⟨by rw [clasico,atajo,h.1.1],fun k l g=>?_⟩,cuenta x d⟩
  rw [clasico] at g
  obtain ⟨j,b,t⟩ := antes l g
  exact h.1.2 _ b t

theorem garner (L : ℕ) : ∃ W C, ∀ w≥W, ∀ d≥techo w C,
    ∃ x, 0<x ∧ ∀ i≤L,
      CodexBAlturaGarner.altura (x+i) (d+w) ∧ mitades (x+i) (d+w)=d ∧
      3^w*(x+i)≤2^d ∧ 2^d≤3^w*(x+i)+2^techo w C := by
  obtain ⟨W,C,a⟩ := exactos L
  refine ⟨W,C,fun w h d g=>?_⟩
  obtain ⟨x,t,e⟩ := a w h d g
  exact ⟨x,t,fun _ f=>by
    obtain ⟨p,r⟩ := e _ f
    exact ⟨(clasica p).1,(clasica p).2,r⟩⟩

end CodexBElUmbralLinealDeLasRachasDeGarner
#print axioms CodexBElUmbralLinealDeLasRachasDeGarner.antes
#print axioms CodexBElUmbralLinealDeLasRachasDeGarner.clasica
#print axioms CodexBElUmbralLinealDeLasRachasDeGarner.garner
