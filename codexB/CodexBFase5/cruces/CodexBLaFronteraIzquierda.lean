import CodexBElPeriodoBreveDelCentro

/- Codex B · R353. El periodo del centro llega a todos los primeros índices salvo uno. Una vez que llega, los siguientes índices pequeños están forzados a la misma frontera. -/
namespace CodexBLaFronteraIzquierda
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

theorem anterior (f : Primera x j i j) (a : 0 < i) :
    bits x (i-1)≠bits x (j-1) := by
  have l := f.1
  intro h
  apply f.2.2.2 (i-1) (j-1) (by omega) (by omega)
  apply paridad.mp
  intro t b
  cases t with
  | zero => exact h
  | succ t =>
    rw [show i-1+(t+1) = i+t by omega,show j-1+(t+1)=j+t by omega]
    exact (paridad.mpr f.2.2.1) t (by omega)

theorem solo_una (f : Primera x j i j) (g : Primera x t r t)
    (a : Cerca N B i j) (b : Cerca N B r t) (l : j<t)
    (w : Tramo (bits x) B d B) (q0 : d≤2*B) :
    Tramo (bits x) i d B ∨ Tramo (bits x) r d B := by
  obtain ⟨p,h,m,s⟩ := comun f g a b l
  have y := empuja s h m w q0
  rcases le_total i r with z|z
  · exact .inr (by rwa [max_eq_right z] at y)
  exact .inl (by rwa [max_eq_left z] at y)

theorem ultimo (f : Primera x j i j) (g : Primera x t r t)
    (a : Cerca N B i j) (b : Cerca N B r t) (l : j<t)
    (e : Tramo (bits x) i d B) (p : 0<d) (q0 : d≤2*B)
    (u0 : Tramo (bits x) u d B) : r≤u := by
  by_contra! y
  apply anterior g (by omega)
  unfold Cerca at a b
  let z := i+(t-1-j)
  have p₁ := e z (by unfold z;omega) (by unfold z;omega)
  have p₂ := copia_a f (z:=z) (by unfold z;omega) (by unfold z;omega)
  have p₃ := copia_a f (z:=z+d) (by unfold z;omega) (by unfold z;omega)
  rw [show z+(j-i)=t-1 by unfold z;omega] at p₂
  rw [show z+d+(j-i)=t-1+d by unfold z;omega] at p₃
  have u₁ := u0 (r-1) (by omega) (by omega)
  have u₂ := copia_a g (z:=r-1+d) (by omega) (by omega)
  rw [show r-1+d+(t-r)=t-1+d by omega] at u₂
  exact u₁.trans (u₂.trans (p₃.symm.trans (p₁.symm.trans p₂)))

theorem dos_juntas (f : Primera x j i j) (g : Primera x t i t) (e : Primera x v i v)
    (a : Cerca N B i j) (b : Cerca N B i t) (c : Cerca N B i v) (l : j<t) (m : t<v) : False := by
  have h : Banda i i := ⟨le_rfl,by omega⟩
  have := tres f g e l m h h h
  unfold Cerca at a b c
  omega

end CodexBLaFronteraIzquierda
#print axioms CodexBLaFronteraIzquierda.anterior
#print axioms CodexBLaFronteraIzquierda.solo_una
#print axioms CodexBLaFronteraIzquierda.ultimo
#print axioms CodexBLaFronteraIzquierda.dos_juntas
