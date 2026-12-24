import CodexBNoHayEscapeRacional

/- Codex B · R415. El exponente de tres es la longitud de la cola, incluso si hubiera ciclos nuevos. El resto del denominador da el periodo. -/
namespace CodexBElPeriodoYLaColaSonAritmeticos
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
open CodexBLaDistanciaSeTriplica (pares difieren cabeza distancia)
open CodexBUnaFraccionUnaSemilla (lee_residuo misma_cifra misma fraccion)
open CodexBLosTritosLeenHaciaAtras (ultima termina atras sufijo prefijo)
open CodexBElMapaNoAdmiteTraslacionesEnteras (Desplaza Breve rigida entera impar resta modulo)
open CodexBLaOrbitaModuloElDenominador (factor calcula retorno reducido une identitaria)
open CodexBLaFraccionDeCadaBucle (Periodico Racional correccion vuelta antes construye tres impar_factor positivo_factor racional)
open CodexBNoHayEscapeRacional (codigo codigo_igual dos doble acotada equivalencia escapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Forma (x d : ℕ) (q p : ℤ) :=
  0<q ∧ q%2=1 ∧ IsCoprime q 3 ∧ IsCoprime p (3^d*q) ∧ Siempre x (3^d*q) p

theorem impar_total (f : q%2=1) (d : ℕ) : (3^d*q)%2=1 := by
  rw [Int.mul_emod,tres,f];decide

theorem sin_tres_factor (w : 0<k) : IsCoprime (8^k-3^k:ℤ) 3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
  rw [pow_succ' (3:ℤ),sub_eq_add_neg,←mul_neg]
  exact separa.pow_left.add_mul_left_left _

theorem divide_factor (z : IsCoprime q 3) (w : 0<k) :
    3^d*q ∣ factor i k ↔ d ≤ i ∧ q∣8^k-3^k := by
  unfold factor
  constructor
  · intro h
    have t : (3:ℤ)^d∣3^i*(8^k-3^k) := (dvd_mul_right _ _).trans h
    have u := (sin_tres_factor w).symm.pow_left.dvd_of_dvd_mul_right t
    have v : (3:ℤ)^d≤3^i := Int.le_of_dvd (by positivity) u
    exact ⟨(pow_le_pow_iff_right₀ (by decide : (1:ℤ)<3)).mp v,
      z.pow_right.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans h)⟩
  rintro ⟨t,v⟩
  exact mul_dvd_mul (pow_dvd_pow _ t) v

theorem fechas (g : Forma x d q p) (i : ℕ) (w : 0<k) :
    iterar i x = iterar (i+k) x ↔ d ≤ i ∧ q∣8^k-3^k := by
  obtain ⟨_,e,z,h,u⟩ := g
  rw [reducido u (impar_total e d) h,divide_factor z w]

theorem avanza (g : Forma x d q p) :
    ∃ r, Siempre (iterar d x) q r := by
  obtain ⟨_,_,_,_,u⟩ := g
  obtain ⟨s,h⟩ := u d
  have t : (3:ℤ)^d∣s := by
    apply separa.symm.pow.dvd_of_dvd_mul_left
    unfold Lee at h
    rw [h]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨r,rfl⟩ := t
  refine ⟨r,fun n=>?_⟩
  obtain ⟨a,v⟩ := resto u h n
  obtain ⟨b,_,c⟩ := divide v separa.symm.pow_left
  exact ⟨b,c⟩

theorem orden (g : Forma x d q p) :
    ∃ k, 0<k ∧ k≤q.toNat ∧ q∣8^k-3^k := by
  obtain ⟨r,h⟩ := avanza g
  obtain ⟨i,k,w,v,t⟩ := acotada g.1 g.2.1 h
  have e : iterar (d+i) x = iterar (d+i+k) x := by rw [add_assoc,sumar d,sumar d];exact t
  exact ⟨k,w,by omega,((fechas g _ w).mp e).2⟩

theorem cola (g : Forma x d q p) (i : ℕ) :
    (∃ k, 0<k ∧ iterar i x = iterar (i+k) x) ↔ d ≤ i := by
  refine ⟨fun ⟨k,w,t⟩=>((fechas g i w).mp t).1,fun v=>?_⟩
  obtain ⟨k,w,_,u⟩ := orden g
  exact ⟨k,w,(fechas g i w).mpr ⟨v,u⟩⟩

end CodexBElPeriodoYLaColaSonAritmeticos
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.impar_total
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.sin_tres_factor
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.divide_factor
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.fechas
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.avanza
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.orden
#print axioms CodexBElPeriodoYLaColaSonAritmeticos.cola
