import CodexBCuatroEstadosTrasLaContraccion

/- Codex B · R402. Certificado finito que fuerza el ciclo positivo. Las dos ramas constantes se excluyen con la altura del viajero de origen. -/
namespace CodexBLecturaQueFuerzaElCiclo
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Final (x : ℕ) (r : ℤ) := (x=1 ∧ r=3) ∨ (x=2 ∧ r=8)

theorem reconoce (z : 0<x) (t : x+1<2^m) (l : 0≤p) (h : p≤11)
    (e : Admite x 55 p m) : Final x p := by
  have r : 0<m := by
    by_contra! v
    rw [show m=0 by omega,pow_zero] at t
    omega
  have a := corta e (show 1≤m from r)
  obtain ⟨u,b⟩ := a
  obtain ⟨a₀,a₁,a₂,a₃⟩ := decodifica l h e
  rcases avanza l h b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · have := (a₀ rfl).eq_of_lt_of_lt (by omega) (by omega)
    omega
  · exact Or.inl ⟨(a₁ rfl).eq_of_lt_of_lt (by omega) (by omega),rfl⟩
  · exact Or.inr ⟨(a₂ rfl).eq_of_lt_of_lt (by omega) (by omega),rfl⟩
  have := (a₃ rfl).eq_of_lt_of_lt t (by omega)
  omega

def Sobra (x n m : ℕ) := 3^n*(x+1)<2^(n+m)

theorem alto (t : Sobra x n m) : iterar n x+1<2^m := by
  have k := primer (d:=n) (x:=x) rfl (Cota.tope n x)
  unfold Sobra at t
  rw [pow_add] at t
  exact Nat.lt_of_mul_lt_mul_left (k.trans_lt t)

theorem forzado (z : 0<x) (a : Cabe p b n) (t : Sobra x n m)
    (g : Admite x (den b) p (n+m)) :
    ∃ r, Final (iterar n x) r ∧ Lee x (den b) p n (3^b*r) := by
  obtain ⟨r,l,h,w,v⟩ := atrapa g a
  exact ⟨r,reconoce (positivo z _) (alto t) l h v,w⟩

theorem chico (e : b≤n) (h : p.natAbs<2^n) : Cabe p b n := by
  have p₀ : -(2:ℤ)^n<p := by
    have : (p.natAbs:ℤ)<2^n := by exact_mod_cast h
    omega
  have p₁ : p-11*(3:ℤ)^b<2^n := by
    have : (p.natAbs:ℤ)<2^n := by exact_mod_cast h
    have : 0<(3:ℤ)^b := by positivity
    omega
  have t : (3:ℤ)^n*2^n≤8^n*3^b := by
    rw [←mul_pow]
    exact (pow_le_pow_left₀ (by decide : (0:ℤ)≤3*2) (by decide : (3:ℤ)*2≤8) n).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by decide)))
  have u := mul_lt_mul_of_pos_left p₀ (show 0<(3:ℤ)^n by positivity)
  rw [mul_neg] at u
  exact ⟨e,(neg_le_neg t).trans_lt u,
    (mul_lt_mul_of_pos_left p₁ (by positivity : 0<(3:ℤ)^n)).trans_le t⟩

theorem cabe (p : ℤ) (b : ℕ) : ∃ n, Cabe p b n :=
  ⟨p.natAbs+b,chico (by omega) (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem sobra (x n : ℕ) : ∃ m, Sobra x n m :=
  ⟨3^n*(x+1),Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

end CodexBLecturaQueFuerzaElCiclo
#print axioms CodexBLecturaQueFuerzaElCiclo.reconoce
#print axioms CodexBLecturaQueFuerzaElCiclo.alto
#print axioms CodexBLecturaQueFuerzaElCiclo.forzado
#print axioms CodexBLecturaQueFuerzaElCiclo.chico
#print axioms CodexBLecturaQueFuerzaElCiclo.cabe
#print axioms CodexBLecturaQueFuerzaElCiclo.sobra
