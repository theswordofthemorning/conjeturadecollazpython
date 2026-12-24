import CodexBComparacionQueRecuperaLaEntrada

/- Codex B · R408. La codificación multiplica por tres el número de bits compartidos por dos enteros distintos. Igualdad exacta en cada prefijo. -/
namespace CodexBLaDistanciaSeTriplica
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa cero uno parte prolonga abre corta prueba unico)
open CodexBLaUnicaFraccionDeUnMapa (escala divide inicio escala_total mismo cruza resto pega)
open CodexBElIntervaloDeDoceEnteros (den Cabe rango absorbe dentro atrapa)
open CodexBCuatroEstadosTrasLaContraccion (avanza decodifica)
open CodexBPrecioInverso (primer)
open CodexBLecturaQueFuerzaElCiclo (Final Sobra reconoce alto forzado chico cabe sobra)
open CodexBLaEntradaPorElCuatro (Entrada unica cambia ciclo bucle llega existe ultimo tinta_ultima)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num final lee completa forma sin_tres reducida altura_positiva altura)
open CodexBElDenominadorEsElReloj (perpetua resuelve denominador precio dilata exacto fecha finita criterio8)
open CodexBUnaSolaCifraDeBaseOcho (cifra acota lee_cifra exacta escala_cifra cierra)
open CodexBComparacionQueRecuperaLaEntrada (comun tamano recupera aparece excluido)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem pares (g : Iguales x y n) : tinta n x=tinta n y := by
  induction n generalizing x y with
  | zero => rw [tinta,tinta]
  | succ n ih =>
    have e : x%2=y%2 := by simpa [iterar] using g 0 (by omega)
    have h : Iguales (T x) (T y) n := by
      intro i w
      simpa only [iterar] using g (i+1) (by omega)
    rw [tinta,tinta,e,ih h]

theorem difieren (l : ¬x ≡ y [MOD 2]) (f : q%2=1)
    (u : Lee x q p 1 r) (t : Lee y q s 1 g) : ¬(2:ℤ)∣p-s := by
  rw [uno] at u t
  unfold Nat.ModEq at l
  rcases Nat.mod_two_eq_zero_or_one x with a|a <;>
    rcases Nat.mod_two_eq_zero_or_one y with b|b <;>
    rw [a] at u <;> rw [b] at t <;> norm_num at u t <;> omega

theorem cabeza (e : Admite x q p (n+1)) :
    ∃ r, Lee x q p n r ∧ Admite (iterar n x) q r 1 := by
  obtain ⟨s,u⟩ := e
  obtain ⟨r,h,t⟩ := abre u
  exact ⟨r,h,s,t⟩

theorem distancia (w : x ≡ y [MOD 2^n]) (l : ¬x ≡ y [MOD 2^(n+1)])
    (f : q%2=1) (u : Admite x q p (n+1)) (t : Admite y q s (n+1)) :
    (8:ℤ)^n∣p-s ∧ ¬(2*8^n:ℤ)∣p-s := by
  obtain ⟨r,h,a⟩ := cabeza u
  obtain ⟨g,k,b⟩ := cabeza t
  have v := criterio.mpr w
  have z : ¬iterar n x ≡ iterar n y [MOD 2] := by
    intro d
    apply l
    apply criterio.mp
    intro i e
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ e) with i₁|rfl
    · exact v _ i₁
    exact d
  have c : ¬(2:ℤ)∣r-g := by
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact difieren z f a b
  have o : Lee x q s n g := by unfold Lee;rw [pares v];exact k
  refine ⟨inicio ⟨r,h⟩ ⟨g,o⟩,?_⟩
  rintro ⟨j,d⟩
  apply c
  refine ⟨3^n*j,?_⟩
  apply mul_left_cancel₀ (show (8:ℤ)^n≠0 by positivity)
  unfold Lee at h o
  linear_combination h - o + 3^n*d

end CodexBLaDistanciaSeTriplica
#print axioms CodexBLaDistanciaSeTriplica.pares
#print axioms CodexBLaDistanciaSeTriplica.difieren
#print axioms CodexBLaDistanciaSeTriplica.cabeza
#print axioms CodexBLaDistanciaSeTriplica.distancia
