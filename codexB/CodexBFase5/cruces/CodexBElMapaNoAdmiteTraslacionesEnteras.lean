import CodexBLosTritosLeenHaciaAtras

/- Codex B · R411. Una traslación entera no nula entre prefijos codificados tiene que crecer exponencialmente. Esta afirmación vale aunque los dos mapas completos sean irracionales. -/
namespace CodexBElMapaNoAdmiteTraslacionesEnteras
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Desplaza (x y n : ℕ) (a : ℤ) := (8:ℤ)^n∣3^n*a+(tinta n x-tinta n y)

def Breve (a : ℤ) (n : ℕ) :=
  -(4*8^n+3^n)<5*(3^n*a) ∧ 5*(3^n*a)<4*8^n+3^n

theorem rigida (g : Desplaza x y n A) (t : Breve A n) : A=0 ∧ x ≡ y [MOD 2^n] := by
  obtain ⟨u,v⟩ := rango n x
  obtain ⟨l,h⟩ := rango n y
  obtain ⟨a,b⟩ := t
  have w : 0<(8:ℤ)^n := by positivity
  unfold Desplaza at g
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs g (by omega)
  have y₁ := atras.mp (show (3:ℤ)^n∣tinta n x-tinta n y from
    ⟨-A,by rw [mul_neg];omega⟩)
  rw [pares (criterio.mpr y₁),sub_self,add_zero] at e
  exact ⟨(mul_eq_zero.mp e).resolve_left (by positivity),y₁⟩

theorem facil (h : (5*A).natAbs<2^n) : Breve A n := by
  have w : ((5*A).natAbs:ℤ)<2^n := by exact_mod_cast h
  have l := mul_lt_mul_of_pos_left (show -(2:ℤ)^n<5*A by omega)
    (show 0<(3:ℤ)^n by positivity)
  have r := mul_lt_mul_of_pos_left (show 5*A<2^n by omega)
    (show 0<(3:ℤ)^n by positivity)
  rw [mul_neg,←mul_pow,mul_left_comm] at l
  rw [←mul_pow,mul_left_comm] at r
  have t := pow_le_pow_left₀ (by decide : (0:ℤ)≤3*2) (by decide : (3:ℤ)*2≤8) n
  have : 0<(8:ℤ)^n := by positivity
  have : 0<(3:ℤ)^n := by positivity
  unfold Breve
  constructor <;> omega

theorem entera (g : ∀ n, Desplaza x y n A) : A=0 ∧ x=y := by
  let n := (5*A).natAbs+x+y
  have v := Nat.lt_two_pow_self (n:=n)
  obtain ⟨l,h⟩ := rigida (g n) (facil (by unfold n at *;omega))
  exact ⟨l,h.eq_of_lt_of_lt (by unfold n at *;omega) (by unfold n at *;omega)⟩

theorem impar (e : q%2=1) : IsCoprime (8:ℤ) q := by
  have h : IsCoprime (2:ℤ) q := ⟨-(q/2),1,by omega⟩
  exact h.pow_left (m:=3)

theorem resta (u : Admite x q p n) (t : Admite y q s n) (e : q%2=1)
    (k : p-s=q*A) : Desplaza x y n A := by
  obtain ⟨r,a⟩ := u
  obtain ⟨g,b⟩ := t
  apply (impar e).pow_left.dvd_of_dvd_mul_left
  refine ⟨r-g,?_⟩
  unfold Lee at a b
  linear_combination b - a - 3^n*k

theorem modulo (u : Siempre x q p) (t : Siempre y q s) (e : q%2=1)
    (k : q∣p-s) : x=y ∧ p=s := by
  obtain ⟨A,h⟩ := k
  obtain ⟨a,b⟩ := entera (fun n=>resta (u n) (t n) e h)
  rw [a,mul_zero] at h
  exact ⟨b,sub_eq_zero.mp h⟩

end CodexBElMapaNoAdmiteTraslacionesEnteras
#print axioms CodexBElMapaNoAdmiteTraslacionesEnteras.rigida
#print axioms CodexBElMapaNoAdmiteTraslacionesEnteras.facil
#print axioms CodexBElMapaNoAdmiteTraslacionesEnteras.entera
#print axioms CodexBElMapaNoAdmiteTraslacionesEnteras.impar
#print axioms CodexBElMapaNoAdmiteTraslacionesEnteras.resta
#print axioms CodexBElMapaNoAdmiteTraslacionesEnteras.modulo
