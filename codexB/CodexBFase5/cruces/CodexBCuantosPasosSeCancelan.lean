import CodexBElUmbralSeAlcanzaEnTodasPartes

/- Codex B · R431. La valoración ternaria de la corrección mide toda la cola común. Si aún no conocemos el encuentro, mide la igualdad de los sufijos de paridad. -/
namespace CodexBCuantosPasosSeCancelan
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
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa parte)
open CodexBLaEntradaPorElCuatro (Entrada)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num)
open CodexBLosTritosLeenHaciaAtras (ultima atras prefijo sufijo)
open CodexBLaIgualdadIdentitariaSinHipotesis (cruce)
open CodexBElRelojDeDosViajeros (PrimeraV centro)
open CodexBElDenominadorExactoDeUnaUve (certificado)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

theorem recta (x y i j u : ℕ) :
    cruce x y (i+u) (j+u)=8^u*3^u*cruce x y i j+
      8^(i+j+u)*(tinta u (iterar j y)-tinta u (iterar i x)) := by
  unfold cruce
  rw [parte,parte,pow_add 8 i,pow_add 8 j,pow_add 8 (i+j),pow_add]
  ring

theorem tritos (x y i j u : ℕ) :
    (3:ℤ)^u∣cruce x y (i+u) (j+u) ↔ iterar i x ≡ iterar j y [MOD 2^u] := by
  rw [recta,dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)]
  rw [Nat.ModEq.comm,←atras]
  exact ⟨fun e=>separa.symm.pow.dvd_of_dvd_mul_left e,fun e=>dvd_mul_of_dvd_right e _⟩

theorem misma (t : iterar u x = iterar u y) (w : x ≡ y [MOD 2^u]) : x=y := by
  have f {x y : ℕ} (m : x≤y) (r : iterar u x = iterar u y)
      (e : x ≡ y [MOD 2^u]) : x=y := by
    obtain ⟨b,g⟩ := (Nat.modEq_iff_dvd' m).mp e
    have l : y=x+2^u*b := by omega
    rw [l,(alzar ..).1] at r
    have p : 3^peso u x*b=0 := by omega
    have := (Nat.mul_eq_zero.mp p).resolve_left (by positivity)
    subst b
    omega
  rcases le_total x y with l|l
  · exact f l t w
  exact (f l t.symm w.symm).symm

theorem cancela (w : iterar (i+u) x = iterar (j+u) y) :
    (3:ℤ)^u∣cruce x y (i+u) (j+u) ↔ iterar i x = iterar j y := by
  rw [tritos]
  rw [sumar,sumar] at w
  exact ⟨misma w,fun e=>by rw [e]⟩

theorem cola (h : u ≤ i) (l : u≤j) (w : iterar i x = iterar j y) :
    (3:ℤ)^u∣cruce x y i j ↔ iterar (i-u) x = iterar (j-u) y := by
  have v : iterar (i-u+u) x = iterar (j-u+u) y := by
    rwa [Nat.sub_add_cancel h,Nat.sub_add_cancel l]
  have e := cancela v
  rwa [Nat.sub_add_cancel h,Nat.sub_add_cancel l] at e

end CodexBCuantosPasosSeCancelan
#print axioms CodexBCuantosPasosSeCancelan.recta
#print axioms CodexBCuantosPasosSeCancelan.tritos
#print axioms CodexBCuantosPasosSeCancelan.misma
#print axioms CodexBCuantosPasosSeCancelan.cancela
#print axioms CodexBCuantosPasosSeCancelan.cola
