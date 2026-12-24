import CodexBFibonacciEnLasPrimerasParejas

/- Codex B · R344. Las primeras parejas se enumeran sólo donde el ancho anterior está limpio. Nunca se repite una pareja después de abandonarla. -/
namespace CodexBElInicioDeCadaCambio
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def Cambio (x j : ℕ) := Separa x (j-1) ∧ ¬Separa x j

theorem antes (h : Primera x k i j) : Separa x (j-1) := by
  by_contra g
  obtain ⟨r,t,e⟩ := existe g
  have w := e.2.1
  have a := h.1
  have u := e.1
  have l : t<j := by omega
  have d := salto e h l
  have m := (par e (otra e h l).1).1
  have := Nat.gcd_pos_of_pos_left (j-i) (by omega : 0<t-r)
  omega

theorem comienzo (h : Primera x k i j) : Primera x j i j := by
  have u := antes h
  exact ⟨h.1,le_rfl,h.2.2.1.of_dvd (pow_dvd_pow 2 h.2.1),fun r t a b g=>
    u _ _ a (by omega) (g.of_dvd (pow_dvd_pow 2 (by omega)))⟩

theorem cambia (h : Primera x k i j) : Cambio x j :=
  ⟨antes h,fun f=>f i j h.1 le_rfl (comienzo h).2.2.1⟩

theorem aparece (h : Cambio x j) : ∃ i, Primera x j i j := by
  obtain ⟨i,t,u⟩ := existe h.2
  have e := u.2.1
  by_cases a : t<j
  · exact False.elim (h.1 i t u.1 (by omega)
      (u.2.2.1.of_dvd (pow_dvd_pow 2 (by omega))))
  rw [show t=j by omega] at u
  exact ⟨i,u⟩

theorem unica (h : Primera x k i j) (e : Primera x n r j) : i=r := by
  have t := orden (comienzo h) (comienzo e) le_rfl
  omega

theorem permanece (h : Primera x k i j) (l : j≤t) :
    Primera x t i j ↔ Coincide x i j t := by
  refine ⟨fun g=>g.2.2.1,fun g=>⟨h.1,l,g,?_⟩⟩
  intro r y a b d
  exact (comienzo h).2.2.2 r y a b (d.of_dvd (pow_dvd_pow 2 l))

theorem exactamente (h : Primera x k i j) (d : iterar i x≠iterar j x) :
    Primera x t i j ↔ j≤t ∧ t≤valor x (i,j) := by
  by_cases l : j≤t
  · rw [permanece h l,and_iff_right l]
    exact valoracion (hasta h d) h.1 le_rfl
  exact ⟨fun g=>False.elim (l g.2.1),fun g=>False.elim (l g.1)⟩

end CodexBElInicioDeCadaCambio
#print axioms CodexBElInicioDeCadaCambio.antes
#print axioms CodexBElInicioDeCadaCambio.comienzo
#print axioms CodexBElInicioDeCadaCambio.cambia
#print axioms CodexBElInicioDeCadaCambio.aparece
#print axioms CodexBElInicioDeCadaCambio.unica
#print axioms CodexBElInicioDeCadaCambio.permanece
#print axioms CodexBElInicioDeCadaCambio.exactamente
