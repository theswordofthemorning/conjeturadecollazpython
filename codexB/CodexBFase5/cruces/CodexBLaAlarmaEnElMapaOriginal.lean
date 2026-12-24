import CodexBElBordeDeCualquierSubfamilia

/- Codex B · R429. La falsa V después de una cabecera común en longitud se ve también desde la raíz. A lo largo de ambas lecturas queda una cifra de diferencia. -/
namespace CodexBLaAlarmaEnElMapaOriginal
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
open CodexBElCincuentaYCincoDistingueElCiclo (minimo unica_forma trivial marca entrada alternativas)
open CodexBElDesplazamientoDelMapaCompleto (W derecha coeficiente mueve desplaza)
open CodexBLaIgualdadIdentitariaSinHipotesis (linea cruce Exacta Entera encuentro universal)
open CodexBElRelojDeDosViajeros (giro dato centro PrimeraV movimiento dos_sentidos)
open CodexBElHuecoEnLaLecturaDeUnaUve (Radio Disco pequeno coincide disco)
open CodexBUnaLecturaFinitaParaTodasLasUves (Suficiente LeeV LeePrimera)
open CodexBElUmbralParaDosEnterosPositivos (Justo positivos justo)
open CodexBEncuentroDieciseis (viajero)
open CodexBLaIgualdadEnElBorde (Borde borde)
open CodexBAlcanzaCadaViajero (clase apunta)
open CodexBElBordeEnTodasLasRachas (tritos ubica)
open CodexBCopiaSimultanea (D alza Q cabecera)
open CodexBCincoFechasDeAjuste (reducido)
open CodexBLaUltimaLecturaQueEngana (Engana simula)
open CodexBElBordeDeCualquierSubfamilia (elige coloca)
open CodexBLaUltimaLecturaQueEngana (ultima_impar ultima_par)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3000000

theorem transferencia (l : 0<m) (g : Engana (iterar d x) (iterar d y) m k) :
    LeePrimera x y 0 (d+m) (d+m+k) ∧ ¬LeeV x y 0 (d+m) (d+m+k+1) 4 := by
  have c : 2^m∣iterar d x+1 := by
    apply (borde (by have := g.frente;omega) g.umbral).mp
    have v := g.izquierda
    have w : 0<2^k := by positivity
    exact ⟨(disco (by decide) (by decide)).mpr
      (by rw [add_zero,iterar,v];simp [Nat.ModEq]),by omega⟩
  have x₁ := ultima_impar (show 2^(m-1+1)∣iterar d x+1 by rwa [Nat.sub_add_cancel l])
  have y₁ := ultima_par (show iterar (m-1+1) (iterar d y)=1 by
    rw [Nat.sub_add_cancel l];exact g.derecha)
  have v := g.izquierda
  have w := g.derecha
  constructor
  · have z : Disco x y 0 (d+m) k 4 := by
      rw [disco (by decide) (by decide),zero_add,sumar,sumar,v,w]
      simp [Nat.ModEq]
    obtain ⟨A,a,b⟩ := z
    have u := CodexBElHuecoEnLaLecturaDeUnaUve.unico a b
    subst A
    rw [zero_add] at a
    refine ⟨_,a,b,Or.inr ?_⟩
    rw [centro,zero_add,pow_zero,one_mul]
    intro h
    have t : (3:ℤ)^1 ∣ tinta (d+(m-1)+1) y-tinta (d+(m-1)+1) x := by
      rw [show d+(m-1)+1=d+m by omega,pow_one];exact h
    have p := (sufijo ..).mp t
    rw [sumar,sumar,pow_one] at p
    unfold bits at x₁ y₁
    unfold Nat.ModEq at p
    omega
  rw [add_assoc (d+m) k]
  intro h
  have a : Disco x y 0 (d+m) (k+1) 4 := by
    unfold Disco
    unfold LeeV at h
    rw [zero_add] at h ⊢
    exact h
  have t := (disco (by decide) (by decide)).mp a
  rw [zero_add,sumar,sumar] at t
  have e : Disco (iterar d x) (iterar d y) 0 m (k+1) 4 :=
    (disco (by decide) (by decide)).mpr (by rw [zero_add];exact t)
  apply g.falla
  unfold Disco at e
  unfold LeeV
  rw [zero_add] at e ⊢
  rwa [add_assoc]

theorem original (p : viajero a) (l : 0<m) (t : iterar (D b+m) y=1) (h N : ℕ) :
    ∃ x∈clase a b h, ∃ k, viajero x ∧ N<x ∧ N≤k ∧
        Engana (iterar (D b) x) (iterar (D b) y) m k ∧
        LeePrimera x y 0 (D b+m) (D b+m+k) ∧
        ¬LeeV x y 0 (D b+m) (D b+m+k+1) 4 := by
  rw [sumar] at t
  obtain ⟨x,c,k,w,v,r,e⟩ := coloca p l t b h N
  exact ⟨x,c,k,w,v,r,e,transferencia l e⟩

end CodexBLaAlarmaEnElMapaOriginal
#print axioms CodexBLaAlarmaEnElMapaOriginal.transferencia
#print axioms CodexBLaAlarmaEnElMapaOriginal.original
