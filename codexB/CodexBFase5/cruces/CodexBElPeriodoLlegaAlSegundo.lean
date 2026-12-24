import CodexBCuatroConIndicePequeno

/- Codex B · R355. El periodo central llega al primer índice de todo cambio que tenga otro anterior en la franja. Tras los dos primeros se fija ese índice. -/
namespace CodexBElPeriodoLlegaAlSegundo
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

theorem pasa (f : Primera x j i j) (g : Primera x t r t)
    (a : Cerca N B i j) (b : Cerca N B r t) (l : j<t)
    (w : Tramo (bits x) B d B) (q0 : d≤2*B) :
    Tramo (bits x) r d B := by
  rcases solo_una f g a b l w q0 with c|c
  · intro z u v
    by_cases h : B≤z
    · exact w _ h v
    unfold Cerca at a b
    let y := i+(t-j)+(z-r)
    have y₀ := c y (by unfold y;omega) (by unfold y;omega)
    have y₁ := copia_a f (z:=y) (by unfold y;omega) (by unfold y;omega)
    have y₂ := copia_a f (z:=y+d) (by unfold y;omega) (by unfold y;omega)
    have z₁ := copia_a g (z:=z) (by omega) (by omega)
    have z₂ := copia_a g (z:=z+d) (by omega) (by omega)
    rw [show y+(j-i)=z+(t-r) by unfold y;omega] at y₁
    rw [show y+d+(j-i)=z+d+(t-r) by unfold y;omega] at y₂
    exact z₁.trans (y₁.symm.trans (y₀.trans (y₂.trans z₂.symm)))
  exact c

theorem quedan (f : Primera x j i j) (g : Primera x t r t)
    (e : Primera x v u v) (h : Primera x n k n)
    (a : Cerca N B i j) (b : Cerca N B r t) (c : Cerca N B u v) (z : Cerca N B k n)
    (l : j<t) (m : t<v) (y : v<n) : u=k ∧ u≤r ∧ i<u := by
  obtain ⟨d,p,q0,s⟩ := comun f g a b l
  have w : Tramo (bits x) B d B := fun z o v=>s z
    (by unfold Cerca at a b;omega) v
  have g₀ := pasa f g a b l w q0
  have e₀ := pasa g e b c m w q0
  have h₀ := pasa e h c z y w q0
  have s₀ := le_antisymm (ultimo g e b c m g₀ p q0 h₀)
    (ultimo g h b z (by omega) g₀ p q0 e₀)
  have s₁ := ultimo g e b c m g₀ p q0 g₀
  refine ⟨s₀,s₁,?_⟩
  by_contra! v₀
  have u₀ : Tramo (bits x) i d B := fun z g₁ g₂=>e₀ _ (by omega) g₂
  have q₁ := ultimo f g a b l u₀ p q0 e₀
  have : r=u := le_antisymm q₁ s₁
  subst r k
  exact dos_juntas g e h b c z m y

end CodexBElPeriodoLlegaAlSegundo
#print axioms CodexBElPeriodoLlegaAlSegundo.pasa
#print axioms CodexBElPeriodoLlegaAlSegundo.quedan
