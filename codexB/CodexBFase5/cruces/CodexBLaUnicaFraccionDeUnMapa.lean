import CodexBLaPalabraDeUnImpar

/- Codex B · R399. Unicidad por congruencias finitas, multiplicación de las dos coordenadas y traslación de una lectura completa. -/
namespace CodexBLaUnicaFraccionDeUnMapa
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem escala (v : Lee x q p n r) (c : ℤ) : Lee x (c*q) (c*p) n (c*r) := by
  unfold Lee at *
  linear_combination c*v

theorem divide (v : Lee x (c*q) (c*p) n r) (u : IsCoprime c 8) :
    ∃ s, r=c*s ∧ Lee x q p n s := by
  unfold Lee at *
  have b : c∣8^n*r := ⟨3^n*p+q*tinta n x,by linear_combination v⟩
  obtain ⟨s,rfl⟩ := u.pow_right.dvd_of_dvd_mul_left b
  refine ⟨s,rfl,?_⟩
  by_cases e : c=0
  · subst c
    obtain ⟨a,b,w⟩ := u
    omega
  apply mul_left_cancel₀ e
  linear_combination v

theorem inicio (g : Admite x q p n) (h : Admite x q r n) : (8:ℤ)^n ∣ p-r := by
  obtain ⟨f,u⟩ := g
  obtain ⟨s,v⟩ := h
  apply (separa.pow (n:=n)).dvd_of_dvd_mul_left
  unfold Lee at *
  exact ⟨f-s,by linear_combination v-u⟩

theorem escala_total (g : Siempre x q p) (c : ℤ) : Siempre x (c*q) (c*p) := by
  intro n
  obtain ⟨s,v⟩ := g n
  exact ⟨_,escala v c⟩

theorem mismo (g : Siempre x q p) (h : Siempre x q r) : p=r := by
  let n := (p-r).natAbs
  have a := inicio (g n) (h n)
  have k : n<((8:ℤ)^n).natAbs := by
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) n)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs a k)

theorem cruza (g : Siempre x q p) (h : Siempre x s r) : s*p=q*r := by
  have t := escala_total g s
  rw [mul_comm s q] at t
  exact mismo t (escala_total h q)

theorem resto (g : Siempre x q p) (t : Lee x q p m r) :
    Siempre (iterar m x) q r := by
  intro n
  obtain ⟨s,v⟩ := g (m+n)
  obtain ⟨f,u,w⟩ := abre v
  rw [unico u t] at w
  exact ⟨s,w⟩

theorem pega (t : Lee x q p m r) (g : Siempre (iterar m x) q r) :
    Siempre x q p := by
  intro n
  obtain ⟨s,v⟩ := g n
  exact corta ⟨s,prolonga t v⟩ (Nat.le_add_left _ _)

end CodexBLaUnicaFraccionDeUnMapa
#print axioms CodexBLaUnicaFraccionDeUnMapa.escala
#print axioms CodexBLaUnicaFraccionDeUnMapa.divide
#print axioms CodexBLaUnicaFraccionDeUnMapa.inicio
#print axioms CodexBLaUnicaFraccionDeUnMapa.escala_total
#print axioms CodexBLaUnicaFraccionDeUnMapa.mismo
#print axioms CodexBLaUnicaFraccionDeUnMapa.cruza
#print axioms CodexBLaUnicaFraccionDeUnMapa.resto
#print axioms CodexBLaUnicaFraccionDeUnMapa.pega
