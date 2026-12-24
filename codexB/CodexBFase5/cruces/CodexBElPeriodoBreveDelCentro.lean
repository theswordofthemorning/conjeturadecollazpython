import CodexBUnaListaDeTodosLosCambios

/- Codex B · R352. Dos parejas cercanas con primer índice pequeño imponen un periodo breve en el solapamiento central. -/
namespace CodexBElPeriodoBreveDelCentro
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
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

def Cerca (N B i j : ℕ) := 5*B≤N ∧ N≤j ∧ j<N+B ∧ i<B

def Tramo (s : ℕ → ℕ) (i d B : ℕ) := ∀ z, i≤z → z<3*B → s z=s (z+d)

theorem copia_a (f : Primera x j i j) (a : i≤z) (b : z < i+j) :
    bits x z=bits x (z+(j-i)) := by
  have e := (paridad.mpr f.2.2.1) (z-i) (by omega)
  have := f.1
  rwa [show i+(z-i)=z by omega,show j+(z-i)=z+(j-i) by omega] at e

theorem diferentes (f : Primera x j i j) (g : Primera x t r t)
    (a : Cerca N B i j) (b : Cerca N B r t) (l : j<t) : j-i≠t-r := by
  have z := basico f g l
  unfold Cerca at a b
  intro e
  rw [←e,Nat.gcd_self] at z
  omega

theorem paso (f : Primera x j i j) (g : Primera x t r t)
    (a : Cerca N B i j) (b : Cerca N B r t) (l : j-i<t-r) :
    0<t-r-(j-i) ∧ t-r-(j-i)≤2*B ∧ Tramo (bits x) (max i r) (t-r-(j-i)) B := by
  unfold Cerca at a b
  refine ⟨by omega,by omega,?_⟩
  intro z u v
  have h := copia_a g (z:=z) (by omega) (by omega)
  have e := copia_a f (z:=z+(t-r-(j-i))) (by omega) (by omega)
  rw [show z+(t-r-(j-i))+(j-i)=z+(t-r) by omega] at e
  exact h.trans e.symm

theorem comun (f : Primera x j i j) (g : Primera x t r t)
    (a : Cerca N B i j) (b : Cerca N B r t) (l : j<t) :
    ∃ d, 0<d ∧ d≤2*B ∧ Tramo (bits x) (max i r) d B := by
  rcases lt_or_gt_of_ne (diferentes f g a b l) with z|z
  · exact ⟨_,paso f g a b z⟩
  rw [max_comm]
  exact ⟨_,paso g f b a z⟩

theorem empuja (e : Tramo s a p B) (l : 0<p) (h : p≤2*B)
    (f : Tramo s B d B) (u : d≤2*B) : Tramo s a d B := by
  have aux (n z : ℕ) (c : B≤z+n) (b : a≤z) (v : z<3*B) : s z=s (z+d) := by
    induction n generalizing z with
    | zero => exact f _ (by omega) v
    | succ n ih =>
      by_cases q : B≤z
      · exact f _ q v
      rw [e z b v,ih (z+p) (by omega) (by omega) (by omega),add_right_comm z p d,
        ←e (z+d) (by omega) (by omega)]
  intro z b v
  exact aux B z (by omega) b v

end CodexBElPeriodoBreveDelCentro
#print axioms CodexBElPeriodoBreveDelCentro.copia_a
#print axioms CodexBElPeriodoBreveDelCentro.diferentes
#print axioms CodexBElPeriodoBreveDelCentro.paso
#print axioms CodexBElPeriodoBreveDelCentro.comun
#print axioms CodexBElPeriodoBreveDelCentro.empuja
