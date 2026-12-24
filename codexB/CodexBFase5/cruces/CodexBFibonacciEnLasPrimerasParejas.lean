import CodexBGirarAdelantaLaPareja

/- Codex B · R343. Entre primeras parejas cuyo inicio cae en la misma escala no caben tres periodos comparables. Cada tercero crece al menos como Fibonacci. -/
namespace CodexBFibonacciEnLasPrimerasParejas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def Banda (i b : ℕ) := i≤b ∧ b≤2*i

theorem crecen (h : Primera x k i j) (e : Primera x n r t)
    (l : j<t) (a : Banda i b) (c : Banda r b) : j-i<t-r := by
  have := crece h e l (c.1.trans a.2)
  omega

theorem cubre (h : Primera x k i j) (v : Banda i b) :
    b+(j-i) ≤ i+k := by
  have := h.1
  have := h.2.1
  unfold Banda at v
  omega

theorem tres (h : Primera x k i j) (e : Primera x n r t) (f : Primera x m u v)
    (l : j<t) (d : t<v) (a : Banda i b) (c : Banda r b) (g : Banda u b) :
    j-i+(t-r)≤v-u := by
  have s := crecen h e l a c
  have q := crecen e f d c g
  by_contra! z
  exact no_gira h a.1 (cubre h a) (by omega : 0<v-u-(t-r)) (by omega)
    (gira (doble h a.1 (cubre h a)) (doble e c.1 (cubre e c)) (doble f g.1 (cubre f g)) s q z)

def Escala (i a : ℕ) := 2^a ≤ i ∧ i<2^(a+1)

theorem banda (e : Escala (i+1) a) : Banda i (2*(2^a-1)) := by
  unfold Escala at e
  rw [pow_succ] at e
  unfold Banda
  omega

theorem dos (h : Primera x k i j) (e : Primera x n r t) (f : Primera x m u v)
    (l : j<t) (d : t<v)
    (a₀ : Escala (i+1) a) (a₁ : Escala (r+1) a) (a₂ : Escala (u+1) a)
    (b₀ : Escala (j-i) b) (b₁ : Escala (t-r) b) (b₂ : Escala (v-u) b) : False := by
  have := tres h e f l d (banda a₀) (banda a₁) (banda a₂)
  unfold Escala at b₀ b₁ b₂
  rw [pow_succ] at b₂
  omega

end CodexBFibonacciEnLasPrimerasParejas
#print axioms CodexBFibonacciEnLasPrimerasParejas.crecen
#print axioms CodexBFibonacciEnLasPrimerasParejas.cubre
#print axioms CodexBFibonacciEnLasPrimerasParejas.tres
#print axioms CodexBFibonacciEnLasPrimerasParejas.banda
#print axioms CodexBFibonacciEnLasPrimerasParejas.dos
