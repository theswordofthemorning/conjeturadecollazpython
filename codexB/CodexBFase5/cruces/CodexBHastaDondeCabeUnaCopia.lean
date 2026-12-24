import CodexBAmpliarTodosLosRelojes

/- Codex B · R394. Presupuesto de bits de una copia de un viaje periódico en cualquiera de los dos sentidos. -/
namespace CodexBHastaDondeCabeUnaCopia
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
open CodexBCadaBloqueLeeUnaLetra (coloca fin)
open CodexBVisita (paso)
open CodexBPrecioInverso (primer)
open CodexBCopiasEnProgresion (positivo)
open CodexBLaParteFijaDelBloque (Plano medio pares impares cota)
open CodexBSubirOBajarConElMismoDibujo (cae trepa)
open CodexBLaUltimaAlarmaAparente (tope ultima reloj)
open CodexBNoSePuedeRepetirUnBloqueEntero (aparente techo distinto)
open CodexBAmpliarTodosLosRelojes (Rompe valora corta exacta_fase)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

theorem transferir (p : 0<L) (g : Dibuja x L H c s) (r : i≤j)
    (u : j*L+k≤2*H) (w : Igual s i j (k/L)) :
    Coincide x (i*L) (j*L) k := by
  have q := Nat.mul_le_mul_right L r
  apply paridad.mp
  intro t h
  rw [g _ (by omega),g _ (by omega)]
  exact sube (K:=k) (c:=c) p w t h

theorem desfasada (v : Marca L d c) (g : Dibuja x L H c s) (r : i≤j)
    (b : j+L≤2*H) (e : i%L≠j%L) :
    iterar i x≠iterar j x ∧ valor x (i,j)<L := by
  have w : ¬Igual (bits x) i j L := by
    intro t
    apply e
    apply fase v le_rfl
    intro k h
    rw [←g _ (by omega),←g _ (by omega)]
    exact t k h
  have t : iterar i x≠iterar j x := fun r=>w (paridad.mpr (by rw [r]))
  exact ⟨t,lt_of_not_ge (mt (valora t).mpr w)⟩

theorem presupuesto (l : 16≤d) (p : 3*d+6≤L) (z : 0<x) (e : u<2)
    (g : Dibuja x L H (cabecera a d u) s) (f : i<j) (y : j*L≤2*H)
    (b : x<2^h) (w : Igual s i j ((2*H-j*L)/L)) :
    306*(2*H-j*L)<306*h+179*peso (j*L) x := by
  have r := transferir (k:=2*H-j*L) (by omega) g f.le (by omega) w
  exact reloj b (Nat.mul_le_mul_right _ f.le) (distinto l p z e g f y) r

theorem periodica (l : 16≤d) (p : 3*d+6≤L) (z : 0<x) (e : u<2)
    (g : Dibuja x L H (cabecera a d u) (bits y)) (f : i<j)
    (b : x<2^h) (w : iterar i y = iterar j y) :
    306*(2*H)<306*h+485*(j*L) := by
  by_cases v : j*L≤2*H
  · have r := presupuesto l p z e g f v b (paridad.mpr (by rw [w]))
    have t := Cota.tope (j*L) x
    omega
  omega

theorem libre (l : 16≤d) (p : 3*d+6≤L) (z : 0<x) (e : u<2)
    (g : ∀ H, Dibuja x L H (cabecera a d u) (bits y)) (n : ℕ) :
    Distintos y n := by
  intro i j f _ w
  have b := Nat.lt_two_pow_self (n:=x)
  have t := periodica l p z e (g (x+j*L)) f b w
  omega

end CodexBHastaDondeCabeUnaCopia
#print axioms CodexBHastaDondeCabeUnaCopia.transferir
#print axioms CodexBHastaDondeCabeUnaCopia.desfasada
#print axioms CodexBHastaDondeCabeUnaCopia.presupuesto
#print axioms CodexBHastaDondeCabeUnaCopia.periodica
#print axioms CodexBHastaDondeCabeUnaCopia.libre
