import CodexBLaFraccionDeCadaBucle

/- Codex B · R414. A denominador fijo la órbita se inyecta en sus residuos. Racionalidad equivale exactamente a repetición de un entero, incluidos los ciclos desconocidos. -/
namespace CodexBNoHayEscapeRacional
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def codigo (z : 0<q) (p : ℤ) : Fin q.toNat :=
  ⟨(p%q).toNat,by
    have := Int.emod_nonneg p z.ne'
    have := Int.emod_lt_of_pos p z
    omega⟩

theorem codigo_igual (z : 0<q) (e : codigo z p=codigo z r) : q∣p-r := by
  have h := congrArg Fin.val e
  change (p%q).toNat=(r%q).toNat at h
  have := Int.emod_nonneg p z.ne'
  have := Int.emod_nonneg r z.ne'
  exact Int.modEq_iff_dvd.mp (show r ≡ p [ZMOD q] by unfold Int.ModEq;omega)

theorem dos (z : 0<q) (g : ℕ → ℤ) : ∃ i j, i<j ∧ j≤q.toNat ∧ q∣g i-g j := by
  let h : Fin (q.toNat+1) → Fin q.toNat := fun a=>codigo z (g a)
  obtain ⟨i,j,t,k⟩ := Fintype.exists_ne_map_eq_of_card_lt h (by simp)
  rcases lt_or_gt_of_ne t with l|l
  · exact ⟨i,j,l,Nat.le_of_lt_succ j.isLt,codigo_igual z k⟩
  exact ⟨j,i,l,Nat.le_of_lt_succ i.isLt,codigo_igual z k.symm⟩

theorem doble (z : 0<q) (f : q%2=1) (u : Siempre x q p) :
    ∃ i j, i<j ∧ j≤q.toNat ∧ iterar i x = iterar j x := by
  unfold Siempre Admite at u
  choose g h using u
  have u : Siempre x q p := fun i=>⟨g i,h i⟩
  obtain ⟨i,j,t,k,v⟩ := dos z g
  exact ⟨i,j,t,k,(modulo (resto u (h i)) (resto u (h j)) f v).1⟩

theorem acotada (z : 0<q) (f : q%2=1) (u : Siempre x q p) :
    ∃ i k, 0<k ∧ i+k≤q.toNat ∧ iterar i x = iterar (i+k) x := by
  obtain ⟨i,j,t,k,w⟩ := doble z f u
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t.le
  exact ⟨i,m,by omega,k,w⟩

theorem equivalencia : Racional x ↔ Periodico x := by
  refine ⟨?_,racional⟩
  rintro ⟨q,p,z,f,u⟩
  obtain ⟨i,k,t,_,w⟩ := acotada z f u
  exact ⟨i,k,t,w⟩

theorem escapa : ¬Racional x ↔ ∀ n, Distintos x n := by
  rw [equivalencia]
  constructor
  · intro h n i j a _ e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a.le
    exact h ⟨i,k,by omega,e⟩
  rintro h ⟨i,k,w,e⟩
  exact h _ _ _ (by omega : i < i+k) le_rfl e

end CodexBNoHayEscapeRacional
#print axioms CodexBNoHayEscapeRacional.codigo_igual
#print axioms CodexBNoHayEscapeRacional.dos
#print axioms CodexBNoHayEscapeRacional.doble
#print axioms CodexBNoHayEscapeRacional.acotada
#print axioms CodexBNoHayEscapeRacional.equivalencia
#print axioms CodexBNoHayEscapeRacional.escapa
