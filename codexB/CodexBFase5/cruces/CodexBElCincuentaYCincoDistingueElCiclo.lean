import CodexBFormaNormalDeTodoRepetidor

/- Codex B · R417. Para un entero positivo el factor sin tres del denominador es 55 exactamente cuando el ciclo es el de 1 y 2. -/
namespace CodexBElCincuentaYCincoDistingueElCiclo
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
open CodexBElPeriodoYLaColaSonAritmeticos (Forma impar_total sin_tres_factor divide_factor fechas orden cola)
open CodexBFormaNormalDeTodoRepetidor (parte_impar cancela fraccion_reducida normal caracterizacion)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem minimo (u : Siempre x q p) (h : IsCoprime p q) (v : Siempre x r s) : q∣r := by
  apply h.symm.dvd_of_dvd_mul_right
  rw [cruza u v]
  exact dvd_mul_right _ _

theorem unica_forma (g : Forma x d q p) (h : Forma x t r s) :
    d=t ∧ q=r ∧ p=s := by
  have e := le_antisymm ((cola h d).mp ((cola g d).mpr le_rfl))
    ((cola g t).mp ((cola h t).mpr le_rfl))
  subst t
  obtain ⟨g₀,_,_,l,u⟩ := g
  obtain ⟨h₀,_,_,k,v⟩ := h
  have a : q∣r := (Int.mul_dvd_mul_iff_left (by positivity : (3:ℤ)^d≠0)).mp (minimo u l v)
  have b : r∣q := (Int.mul_dvd_mul_iff_left (by positivity : (3:ℤ)^d≠0)).mp (minimo v k u)
  have w := le_antisymm (Int.le_of_dvd h₀ a) (Int.le_of_dvd g₀ b)
  subst r
  exact ⟨rfl,rfl,mismo u v⟩

theorem trivial (e : Entrada x d) : Forma x d 55 (num x d) :=
  ⟨by decide,by decide,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),
    reducida e,completa e⟩

theorem marca (z : 0<x) (g : Forma x d q p) :
    LlegaA1 x ↔ q=55 := by
  constructor
  · intro t
    obtain ⟨j,h⟩ := (existe z).mp t
    exact (unica_forma g (trivial h)).2.1
  intro e
  subst q
  exact resuelve (b:=d) z g.2.2.2.2

theorem entrada (z : 0<x) (g : Forma x d 55 p) : Entrada x d ∧ p=num x d := by
  obtain ⟨j,e⟩ := (existe z).mp ((marca z g).mpr rfl)
  obtain ⟨rfl,_,t⟩ := unica_forma g (trivial e)
  exact ⟨e,t⟩

theorem positivo (z : 0<x) : (∃ d p, Forma x d 55 p) ↔ LlegaA1 x := by
  refine ⟨fun ⟨_,_,g⟩=>(marca z g).mpr rfl,fun t=>?_⟩
  obtain ⟨d,e⟩ := (existe z).mp t
  exact ⟨d,_,trivial e⟩

theorem alternativas (z : 0<x) : ¬LlegaA1 x ↔
    (∀ n, Distintos x n) ∨ ∃ d q p, Forma x d q p ∧ q≠55 := by
  rw [←escapa]
  constructor
  · intro t
    by_cases r : Racional x
    · obtain ⟨d,q,p,g⟩ := normal r
      exact Or.inr ⟨d,q,p,g,mt (marca z g).mpr t⟩
    exact Or.inl r
  rintro (h|⟨d,q,p,g,k⟩) t
  · obtain ⟨i,e⟩ := (existe z).mp t
    exact h (equivalencia.mpr (caracterizacion.mp ⟨i,55,_,trivial e⟩))
  exact k ((marca z g).mp t)

end CodexBElCincuentaYCincoDistingueElCiclo
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.minimo
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.unica_forma
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.trivial
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.marca
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.entrada
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.positivo
#print axioms CodexBElCincuentaYCincoDistingueElCiclo.alternativas
