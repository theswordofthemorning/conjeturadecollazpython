import CodexBNumeradorDeLaPrimeraEntrada

/- Codex B · R405. Una sola divisibilidad de longitud suficiente reconoce el mapa entero. El primer exponente admisible es la fecha exacta de entrada. -/
namespace CodexBElDenominadorEsElReloj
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem perpetua (z : 0<x) (a : Cabe p b n) (t : Sobra x n m)
    (g : Admite x (den b) p (n+m)) : Siempre x (den b) p ∧ LlegaA1 x := by
  obtain ⟨r,f,h⟩ := forzado z a t g
  refine ⟨pega h (escala_total (ciclo f) (3^b)),llega (d:=n) ?_⟩
  rcases f with ⟨u,_⟩|⟨u,_⟩ <;> simp [u]

theorem resuelve (z : 0<x) (g : Siempre x (den b) p) : LlegaA1 x := by
  obtain ⟨n,r⟩ := cabe p b
  obtain ⟨m,w⟩ := sobra x n
  exact (perpetua z r w (g (n+m))).2

theorem denominador (e : Entrada x d) (g : Siempre x q p) : den d ∣ q := by
  apply (reducida e).symm.dvd_of_dvd_mul_left
  rw [mul_comm,cruza (completa e) g]
  exact dvd_mul_right _ _

theorem precio (e : Entrada x d) (g : Siempre x (den b) p) : d≤b := by
  have a := denominador e g
  unfold den at a
  have t := (Int.mul_dvd_mul_iff_right (by decide : (55:ℤ)≠0)).mp a
  have u : (3:ℤ)^d≤3^b := Int.le_of_dvd (by positivity) t
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<3)).mp u

theorem dilata (e : Entrada x d) (t : d≤b) :
    Siempre x (den b) (3^(b-d)*num x d) := by
  have u := escala_total (completa e) (3^(b-d))
  rw [den,←mul_assoc,←pow_add,Nat.sub_add_cancel t] at u
  exact u

theorem exacto (z : 0<x) : Siempre x (den b) p ↔
    ∃ d, Entrada x d ∧ d≤b ∧ p=3^(b-d)*num x d := by
  constructor
  · intro g
    obtain ⟨d,e⟩ := (existe z).mp (resuelve z g)
    have t := precio e g
    exact ⟨d,e,t,mismo g (dilata e t)⟩
  rintro ⟨d,e,t,rfl⟩
  exact dilata e t

theorem fecha (z : 0<x) : Entrada x b ↔
    ∃ p, Siempre x (den b) p ∧ IsCoprime p (den b) := by
  refine ⟨fun e=>⟨_,completa e,reducida e⟩,?_⟩
  rintro ⟨p,g,k⟩
  obtain ⟨d,e,t,u⟩ := (exacto z).mp g
  have h : den b ∣ den d := by
    apply k.symm.dvd_of_dvd_mul_left
    rw [mul_comm,cruza g (completa e)]
    exact dvd_mul_right _ _
  have l : (3:ℤ)^b≤3^d :=
    Int.le_of_dvd (by positivity) ((Int.mul_dvd_mul_iff_right (by decide : (55:ℤ)≠0)).mp h)
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<3)).mp l
  rwa [show b=d by omega]

theorem finita (z : 0<x) (a : Cabe p b n) (t : Sobra x n m) :
    (8:ℤ)^(n+m) ∣ 3^(n+m)*p+den b*tinta (n+m) x ↔
    ∃ d, Entrada x d ∧ d≤b ∧ p=3^(b-d)*num x d := by
  rw [←prueba,←exacto z]
  exact ⟨fun g=>(perpetua z a t g).1,fun g=>g _⟩

theorem criterio8 (z : 0<x) : LlegaA1 x ↔ ∃ b p, Siempre x (den b) p := by
  refine ⟨fun g=>?_,fun ⟨_,_,g⟩=>resuelve z g⟩
  obtain ⟨d,e⟩ := (existe z).mp g
  exact ⟨d,_,completa e⟩

theorem global : Collatz ↔ ∀ x, 0<x → ∃ b p, Siempre x (den b) p :=
  ⟨fun g x z=>(criterio8 z).mp (g x z),fun g x z=>(criterio8 z).mpr (g x z)⟩

end CodexBElDenominadorEsElReloj
#print axioms CodexBElDenominadorEsElReloj.perpetua
#print axioms CodexBElDenominadorEsElReloj.resuelve
#print axioms CodexBElDenominadorEsElReloj.denominador
#print axioms CodexBElDenominadorEsElReloj.precio
#print axioms CodexBElDenominadorEsElReloj.dilata
#print axioms CodexBElDenominadorEsElReloj.exacto
#print axioms CodexBElDenominadorEsElReloj.fecha
#print axioms CodexBElDenominadorEsElReloj.finita
#print axioms CodexBElDenominadorEsElReloj.criterio8
#print axioms CodexBElDenominadorEsElReloj.global
