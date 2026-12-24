import CodexBLaUnicaFraccionDeUnMapa

/- Codex B · R400. El denominador auxiliar pierde una potencia de tres por fecha. La contracción encierra el numerador en doce enteros. -/
namespace CodexBElIntervaloDeDoceEnteros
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def den (b : ℕ) : ℤ := 3^b*55

def Cabe (p : ℤ) (b n : ℕ) :=
  b≤n ∧ -(8^n*3^b)<3^n*p ∧ 3^n*(p-11*3^b)<8^n*3^b

theorem rango (n x : ℕ) : 0≤tinta n x ∧ 5*tinta n x≤8^n-3^n := by
  induction n generalizing x with
  | zero => norm_num [tinta]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (T x)
    rw [tinta,pow_succ,pow_succ]
    have : 0≤(3:ℤ)^n := by positivity
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] <;> push_cast <;> omega

theorem absorbe (g : Lee x (den b) p n r) (l : b≤n) : (3:ℤ)^b ∣ r := by
  apply (separa.symm.pow (n:=n)).dvd_of_dvd_mul_left
  unfold Lee den at g
  rw [g]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ l) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem dentro (g : Lee x (den b) p n (3^b*r)) (t : Cabe p b n) : 0≤r ∧ r≤11 := by
  obtain ⟨_,h₁,h₂⟩ := t
  have f : 0<(8:ℤ)^n*3^b := by positivity
  have a := mul_nonneg (by positivity : 0≤(3:ℤ)^b) (rango n x).1
  have z := mul_le_mul_of_nonneg_left (rango n x).2 (show 0≤(3:ℤ)^b by positivity)
  unfold Lee den at g
  constructor
  · have e : 8^n*3^b*(-1)<8^n*3^b*r := by
      linear_combination h₁ - g + 55*a
    have := lt_of_mul_lt_mul_left e f.le
    omega
  have e : 8^n*3^b*r<8^n*3^b*12 := by
    linear_combination g + h₂ + 11*z
  have := lt_of_mul_lt_mul_left e f.le
  omega

theorem atrapa (g : Admite x (den b) p (n+m)) (t : Cabe p b n) :
    ∃ r, 0≤r ∧ r≤11 ∧ Lee x (den b) p n (3^b*r) ∧ Admite (iterar n x) 55 r m := by
  obtain ⟨y,a⟩ := g
  obtain ⟨s,u,v⟩ := abre a
  obtain ⟨r,rfl⟩ := absorbe u t.1
  obtain ⟨l,h⟩ := dentro u t
  obtain ⟨s,_,e⟩ := divide (c:=(3:ℤ)^b) (q:=55) v separa.symm.pow_left
  exact ⟨r,l,h,u,s,e⟩

end CodexBElIntervaloDeDoceEnteros
#print axioms CodexBElIntervaloDeDoceEnteros.rango
#print axioms CodexBElIntervaloDeDoceEnteros.absorbe
#print axioms CodexBElIntervaloDeDoceEnteros.dentro
#print axioms CodexBElIntervaloDeDoceEnteros.atrapa
