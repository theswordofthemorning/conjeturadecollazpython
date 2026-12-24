import CodexBTresMarcasEnLaPalabra

/- Codex B · R366. Dos primeras parejas y sus fechas exactas de ruptura en las marcas. La primera compara posiciones seguidas. La segunda compara los dos huecos. -/
namespace CodexBLosDosRelojesDeLasMarcas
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
open CodexBTresMarcasEnLaPalabra (Hueco Marcas cual central derecha)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

def Reloj (x i j m : ℕ) :=
  Primera x j i j ∧ iterar i x≠iterar j x ∧ valor x (i,j)=m

theorem exacto (l : i<j) (w : j≤m) (e : Igual (bits x) i j m)
    (d : bits x (i+m)≠bits x (j+m))
    (f : ∀ r t, r<t → t<j → ¬Igual (bits x) r t j) : Reloj x i j m := by
  have p : Primera x j i j := ⟨l,le_rfl,paridad.mp (recorta e w),
    fun r t a b g=>f r t a b (paridad.mpr g)⟩
  have s : ¬Coincide x i j (m+1) := fun g=>d ((paridad.mpr g) m (by omega))
  have z : iterar i x≠iterar j x := fun h=>s (by unfold Coincide;rw [h])
  have r := (valoracion (hasta p z) l le_rfl).mp (paridad.mp e)
  have t : ¬m+1≤valor x (i,j) := fun b=>s ((valoracion (hasta p z) l le_rfl).mpr b)
  exact ⟨p,z,by omega⟩

theorem corto (g : Hueco (bits x) u v b c) : Reloj x b (b+1) (c-b-2) := by
  have p := g.pos
  have h := g.dist
  apply exacto (by omega) (by omega)
  · intro k l
    rw [g.fondo (b+k) (by omega) (by omega),g.fondo (b+1+k) (by omega) (by omega)]
  · rw [show b+1+(c-b-2)=c-1 by omega,g.final,g.fondo _ (by omega) (by omega)]
    exact g.dif.symm
  intro r t l w e
  have z := e (b-1-r) (by omega)
  rw [show r+(b-1-r)=b-1 by omega,g.inicio,g.fondo _ (by omega) (by omega)] at z
  exact g.dif z

theorem largo (g : Marcas (bits x) u v a b c) : Reloj x a (c-b+a) (c-a-1) := by
  have p := g.izq.pos
  have h := g.izq.dist
  have w := g.der.dist
  apply exacto (by omega) (by omega)
  · intro k l
    rcases lt_trichotomy (a+k) (b-1) with d|d|d
    · rw [g.izq.fondo _ (by omega) d,g.der.fondo _ (by omega) (by omega)]
    · rw [d,show c-b+a+k=c-1 by omega,g.izq.final,g.der.final]
    rw [g.der.fondo _ (by omega) (by omega),g.cola _ (by omega) (by omega)]
  · rw [show a+(c-a-1)=c-1 by omega,g.der.final,g.cola _ (by omega) (by omega)]
    exact g.der.dif
  intro r t l v₀ e
  by_cases i : r<b
  · obtain ⟨y,z⟩ := central g l (by omega) i (by omega) e
    omega
  have := derecha g l (by omega) (by omega) (by omega) e
  omega

theorem lectura (r : Reloj x i j m) :
    Cambio x j ∧ primer x j = i ∧ ∀ k, Primera x k i j ↔ j≤k ∧ k≤m := by
  exact ⟨cambia r.1,unica (posicion (cambia r.1)) r.1,
    fun k=>by rw [exactamente r.1 r.2.1,r.2.2]⟩

end CodexBLosDosRelojesDeLasMarcas
#print axioms CodexBLosDosRelojesDeLasMarcas.exacto
#print axioms CodexBLosDosRelojesDeLasMarcas.corto
#print axioms CodexBLosDosRelojesDeLasMarcas.largo
#print axioms CodexBLosDosRelojesDeLasMarcas.lectura
