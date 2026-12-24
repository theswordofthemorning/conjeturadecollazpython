import CodexBLaDistanciaSeTriplica

/- Codex B · R409. En cada profundidad hay una copia exacta del árbol binario entre los residuos octales. Una fracción determina un único viajero. -/
namespace CodexBUnaFraccionUnaSemilla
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem lee_residuo (f : q%2=1) (u : Admite x q p n) (v : Admite y q s n) :
    x ≡ y [MOD 2^n] ↔ (8:ℤ)^n∣p-s := by
  constructor
  · intro t
    have k : Admite x q s n := by rw [prueba,pares (criterio.mpr t),←prueba];exact v
    exact inicio u k
  intro h
  by_contra w
  have a : ∃ i, ¬x ≡ y [MOD 2^i] := ⟨n,w⟩
  have l := Nat.find_min' a w
  have r := Nat.find_spec a
  have b : 0<Nat.find a := by
    by_contra! z
    rw [show Nat.find a=0 by omega] at r
    simp [Nat.ModEq,Nat.mod_one] at r
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  have o := Nat.find_min a (show i<Nat.find a by omega)
  rw [e] at r l
  apply (distancia (not_not.mp o) r f (corta u l) (corta v l)).2
  apply dvd_trans _ h
  apply dvd_trans _ (pow_dvd_pow (8:ℤ) l)
  rw [pow_succ']
  exact mul_dvd_mul_right (by decide : (2:ℤ)∣8) _

theorem misma_cifra (f : q%2=1) :
    x ≡ y [MOD 2^n] ↔ cifra x n q=cifra y n q := by
  obtain ⟨u,v⟩ := acota x n q
  obtain ⟨a,b⟩ := acota y n q
  rw [lee_residuo f (lee_cifra ..) (lee_cifra ..),←Int.modEq_iff_dvd]
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt u v,Int.emod_eq_of_lt a b,eq_comm]

theorem misma (f : q%2=1) (g : Siempre x q p) (h : Siempre y q p) : x=y := by
  have u := (lee_residuo f (g (x+y)) (h _)).mpr (by simp)
  have v := Nat.lt_two_pow_self (n:=x+y)
  exact u.eq_of_lt_of_lt (by omega) (by omega)

theorem fraccion (f : q%2=1) (t : r%2=1) (g : Siempre x q p) (h : Siempre y r s) :
    x=y ↔ r*p=q*s := by
  refine ⟨fun e=>by subst y;exact cruza g h,?_⟩
  intro e
  have v := escala_total g r
  rw [e,mul_comm r q] at v
  exact misma (by rw [Int.mul_emod,f,t];decide) v (escala_total h q)

end CodexBUnaFraccionUnaSemilla
#print axioms CodexBUnaFraccionUnaSemilla.lee_residuo
#print axioms CodexBUnaFraccionUnaSemilla.misma_cifra
#print axioms CodexBUnaFraccionUnaSemilla.misma
#print axioms CodexBUnaFraccionUnaSemilla.fraccion
