import CodexBSubirOBajarConElMismoDibujo

/- Codex B · R392. Los inicios de bloque están estrictamente ordenados. En una copia de altura H sólo caben primeras parejas aparentes por encima de la escala. -/
namespace CodexBNoSePuedeRepetirUnBloqueEntero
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2900000

theorem altura (l : 16≤d) (p : 2*d+4≤L) (z : 0<x)
    (g : Dibuja x L H (cabecera a d 1) s) (y : n*L≤2*H) :
    64^n*iterar (n*L) x≤x := by
  induction n with
  | zero => simp only [zero_mul,iterar,pow_zero,one_mul,le_refl]
  | succ n ih =>
    have q := cae l p z g y
    rw [pow_succ,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ q)
    apply ih
    rw [Nat.succ_mul] at y
    omega

theorem cabe (l : 16≤d) (p : 2*d+4≤L) (z : 0<x)
    (g : Dibuja x L H (cabecera a d 1) s) (y : n*L≤2*H) (t : x<2^h) : 6*n<h := by
  have w := Nat.le_mul_of_pos_right (64^n) (positivo z (n*L))
  have r := (w.trans (altura l p z g y)).trans_lt t
  rw [show 64=2^6 by decide,←pow_mul] at r
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp r

theorem subidas (l : 16≤d) (p : 3*d+6≤L)
    (g : Dibuja x L H (cabecera a d 0) s) (y : n*L≤2*H) :
    8^n*x ≤ iterar (n*L) x := by
  induction n with
  | zero => simp only [zero_mul,iterar,pow_zero,one_mul,le_refl]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    apply le_trans _ (trepa l p g y)
    apply Nat.mul_le_mul_left
    apply ih
    rw [Nat.succ_mul] at y
    omega

theorem distinto (l : 16≤d) (p : 3*d+6≤L) (z : 0<x) (e : u<2)
    (g : Dibuja x L H (cabecera a d u) s) (f : i<j) (y : j*L≤2*H) :
    iterar (i*L) x≠iterar (j*L) x := by
  have r (t : ℕ) (h : t<j) : (t+1)*L≤2*H :=
    (Nat.mul_le_mul_right L h).trans y
  rcases show u=0 ∨ u=1 by omega with rfl|rfl
  · have q : StrictMonoOn (fun k=>iterar (k*L) x) (Set.Iic j) := by
      apply strictMonoOn_Iic_of_lt_succ
      intro t h
      change iterar (t*L) x < iterar ((t+1)*L) x
      have w := trepa l p g (r t h)
      have := positivo z (t*L)
      omega
    exact (q f.le (show j≤j from le_rfl) f).ne
  have q : StrictAntiOn (fun k=>iterar (k*L) x) (Set.Iic j) := by
    apply strictAntiOn_Iic_of_succ_lt
    intro t h
    change iterar ((t+1)*L) x < iterar (t*L) x
    have w := cae l (by omega) z g (r t h)
    have := positivo z ((t+1)*L)
    omega
  exact (q f.le (show j≤j from le_rfl) f).ne.symm

theorem aparente (l : 16≤d) (p : 3*d+6≤L) (z : 0<x) (e : u<2)
    (g : Dibuja x L H (cabecera a d u) s) (v : L≤K) (b : K≤H)
    (m : Primera x K I J) : iterar I x≠iterar J x := by
  obtain ⟨i,j,r,rfl,rfl⟩ := (escala (marca (by omega) a e) g v b).mp m
  exact distinto l p z e g r.1 (m.2.1.trans (by omega))

theorem techo (l : 16≤d) (p : 3*d+6≤L) (z : 0<x) (e : u<2)
    (g : Dibuja x L H (cabecera a d u) s) (v : L≤K) (b : K≤H)
    (m : Primera x K I J) (t : x<2^h) :
    K≤tope h ∧ 306*K<306*h+179*peso J x := by
  have q := aparente l p z e g v b m
  exact ⟨le_of_not_gt (fun h=>q (ultima t m h)),reloj t m.1.le q m.2.2.1⟩

end CodexBNoSePuedeRepetirUnBloqueEntero
#print axioms CodexBNoSePuedeRepetirUnBloqueEntero.altura
#print axioms CodexBNoSePuedeRepetirUnBloqueEntero.cabe
#print axioms CodexBNoSePuedeRepetirUnBloqueEntero.subidas
#print axioms CodexBNoSePuedeRepetirUnBloqueEntero.distinto
#print axioms CodexBNoSePuedeRepetirUnBloqueEntero.aparente
#print axioms CodexBNoSePuedeRepetirUnBloqueEntero.techo
