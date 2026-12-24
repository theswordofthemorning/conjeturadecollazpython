import CodexBElUmbralLinealDeLasRachasDeGarner

/- Codex B · R627. El umbral lineal sirve para todos los restos de cualquier módulo y tantas filas completas como se deseen. -/
namespace CodexBFilasCompletasALaFechaElegida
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem alinea (u : 0<m) (_p : 0<x) (e : ∀ i≤m*(L+2), P (x+i)) :
    ∃ t, 0<t ∧ ∀ i≤L, ∀ r<m, P (r+m*(t+i)) := by
  let t := x/m+1
  have a := Nat.mod_add_div x m
  have b := Nat.mod_lt x u
  have c : m*t=m*(x/m)+m := by unfold t;ring
  refine ⟨t,Nat.succ_pos _,fun i l r k=>?_⟩
  have q := Nat.mul_le_mul_left m l
  have f : r+m*(t+i)=r+(m*t+m*i) := by ring
  have z : m*(L+2)=m*L+2*m := by ring
  obtain ⟨j,v⟩ := Nat.exists_eq_add_of_le (show x≤r+m*(t+i) by omega)
  rw [v]
  exact e j (by omega)

theorem rachas (p : 0<m) (L : ℕ) :
    ∃ W C, ∀ w≥W, ∀ d≥techo w C,
      ∃ t, 0<t ∧ ∀ i≤L, ∀ r<m, PrimeraConPeso w d (r+m*(t+i)) ∧
        3^w*(r+m*(t+i))≤2^d ∧ 2^d≤3^w*(r+m*(t+i))+2^techo w C := by
  obtain ⟨W,C,f⟩ := exactos (m*(L+2))
  refine ⟨W,C,fun w h d a=>?_⟩
  obtain ⟨x,g,e⟩ := f _ h _ a
  exact alinea (P:=fun v=>PrimeraConPeso w d v ∧
    3^w*v≤2^d ∧ 2^d≤3^w*v+2^techo w C) p g e

theorem padres (L : ℕ) : ∃ W C, ∀ w≥W, ∀ d≥techo w C,
    ∃ t, 0<t ∧ ∀ i≤L, ∀ r<589824,
      CodexBAlturaGarner.altura (r+589824*(t+i)) (d+w) ∧ mitades (r+589824*(t+i)) (d+w)=d := by
  obtain ⟨W,C,f⟩ := rachas (by decide : 0<589824) L
  refine ⟨W,C,fun w h d a=>?_⟩
  obtain ⟨t,l,e⟩ := f _ h _ a
  exact ⟨t,l,fun _ p _ q=>clasica (e _ p _ q).1⟩

end CodexBFilasCompletasALaFechaElegida
#print axioms CodexBFilasCompletasALaFechaElegida.alinea
#print axioms CodexBFilasCompletasALaFechaElegida.rachas
#print axioms CodexBFilasCompletasALaFechaElegida.padres
