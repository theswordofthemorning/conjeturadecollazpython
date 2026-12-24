import CodexBElDenominadorEsElReloj

/- Codex B · R406. Representante positivo o cero a cualquier profundidad. El mismo dato sirve para todos los denominadores. -/
namespace CodexBUnaSolaCifraDeBaseOcho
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def bruto (x n : ℕ) (q : ℤ) :=
  -(Int.gcdA (3^n) (8^n)*q*tinta n x)

def cifra (x n : ℕ) (q : ℤ) := bruto x n q%8^n

theorem acota (x n : ℕ) (q : ℤ) : 0≤cifra x n q ∧ cifra x n q<8^n :=
  ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem traslada (e : Admite x q p n) (h : p ≡ r [ZMOD 8^n]) : Admite x q r n := by
  rw [prueba] at *
  exact ((h.mul_left _).add_right _).dvd_iff.mp e

theorem lee_bruto (x n : ℕ) (q : ℤ) : Admite x q (bruto x n q) n := by
  have t := Int.gcd_eq_gcd_ab (3^n) (8^n)
  have u := Int.isCoprime_iff_gcd_eq_one.mp (separa.symm.pow (m:=n) (n:=n))
  rw [u] at t
  push_cast at t
  rw [prueba,bruto]
  refine ⟨Int.gcdB (3^n) (8^n)*q*tinta n x,?_⟩
  linear_combination q*tinta n x*t

theorem lee_cifra (x n : ℕ) (q : ℤ) : Admite x q (cifra x n q) n :=
  traslada (lee_bruto ..) (by unfold cifra Int.ModEq;rw [Int.emod_emod])

theorem exacta (e : Admite x q p n) : cifra x n q=p%8^n := by
  have h : p ≡ cifra x n q [ZMOD 8^n] := Int.modEq_iff_dvd.mpr (inicio (lee_cifra ..) e)
  obtain ⟨l,t⟩ := acota x n q
  exact (Int.emod_eq_of_lt l t).symm.trans h.symm

theorem escala_cifra (x n : ℕ) (q c : ℤ) :
    cifra x n (c*q)=(c*cifra x n q)%8^n := by
  obtain ⟨r,g⟩ := lee_cifra x n q
  exact exacta ⟨_,escala g c⟩

theorem recorta (e : m≤n) (x : ℕ) (q : ℤ) :
    cifra x m q=cifra x n q%8^m := exacta (corta (lee_cifra ..) e)

theorem cierra (x n b : ℕ) : cifra x n (den b)=(3^b*cifra x n 55)%8^n :=
  escala_cifra x n 55 _

end CodexBUnaSolaCifraDeBaseOcho
#print axioms CodexBUnaSolaCifraDeBaseOcho.acota
#print axioms CodexBUnaSolaCifraDeBaseOcho.traslada
#print axioms CodexBUnaSolaCifraDeBaseOcho.lee_bruto
#print axioms CodexBUnaSolaCifraDeBaseOcho.lee_cifra
#print axioms CodexBUnaSolaCifraDeBaseOcho.exacta
#print axioms CodexBUnaSolaCifraDeBaseOcho.escala_cifra
#print axioms CodexBUnaSolaCifraDeBaseOcho.recorta
#print axioms CodexBUnaSolaCifraDeBaseOcho.cierra
