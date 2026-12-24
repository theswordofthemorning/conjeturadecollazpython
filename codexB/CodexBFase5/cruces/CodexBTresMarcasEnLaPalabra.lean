import CodexBCuantasFalsasAlarmasEnTotal

/- Codex B · R365. Tres marcas aisladas. Dónde puede empezar una repetición que ve la marca central. Los índices a, b, c señalan las posiciones siguientes a las marcas. -/
namespace CodexBTresMarcasEnLaPalabra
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b c u v h g d N B m w : ℕ}
set_option maxHeartbeats 2150000

structure Hueco (s : ℕ → ℕ) (u v a b : ℕ) : Prop where
  dif : u≠v
  pos : 0<a
  dist : 2*a+3≤b
  inicio : s (a-1)=u
  final : s (b-1)=u
  fondo : ∀ k, a≤k → k<b-1 → s k=v

structure Marcas (s : ℕ → ℕ) (u v a b c : ℕ) : Prop where
  izq : Hueco s u v a b
  der : Hueco s u v b c
  cola : ∀ k, c≤k → k<2*c → s k=v

theorem cual (g : Marcas s u v a b c) (l : b≤k) (t : k<2*c) :
    s k=u ↔ k=c-1 := by
  have p := g.der.dist
  refine ⟨fun e=>?_,fun e=>e.symm ▸ g.der.final⟩
  by_contra r
  rcases lt_or_gt_of_ne r with h|h
  · exact g.der.dif (e.symm.trans (g.der.fondo k l h))
  exact g.der.dif (e.symm.trans (g.cola k (by omega) t))

theorem central (g : Marcas s u v a b c) (l : i<j) (t : j≤c) (v₀ : i<b)
    (w : b≤k) (e : Igual s i j k) : a ≤ i ∧ j=c-b+i := by
  have p := g.izq.pos
  have h := g.izq.dist
  have r := g.der.dist
  have f := e (b-1-i) (by omega)
  rw [show i+(b-1-i)=b-1 by omega,g.izq.final] at f
  have z := (cual g (k:=j+(b-1-i)) (by omega) (by omega)).mp f.symm
  refine ⟨?_,by omega⟩
  by_contra! d
  have y := e (a-1-i) (by omega)
  rw [show i+(a-1-i)=a-1 by omega,g.izq.inicio] at y
  have := (cual g (k:=j+(a-1-i)) (by omega) (by omega)).mp y.symm
  omega

theorem derecha (g : Marcas s u v a b c) (l : i<j) (t : j≤c) (v₀ : b ≤ i)
    (hj : j≤k) (e : Igual s i j k) : j+k<c := by
  have p := g.der.dist
  by_contra! w
  rcases lt_or_eq_of_le t with z|z
  · have r := e (c-1-j) (by omega)
    rw [show j+(c-1-j)=c-1 by omega,g.der.final] at r
    have := (cual g (k:= i+(c-1-j)) (by omega) (by omega)).mp r
    omega
  have r := e (c-1-i) (by omega)
  rw [show i+(c-1-i)=c-1 by omega,g.der.final] at r
  have := (cual g (k:=j+(c-1-i)) (by omega) (by omega)).mp r.symm
  omega

end CodexBTresMarcasEnLaPalabra
#print axioms CodexBTresMarcasEnLaPalabra.cual
#print axioms CodexBTresMarcasEnLaPalabra.central
#print axioms CodexBTresMarcasEnLaPalabra.derecha
