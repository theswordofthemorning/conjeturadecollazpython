import CodexBLaIgualdadEnElBorde

/- Codex B · R426. Las falsas coincidencias con 1 en el borde exacto admiten tritos libres. La colocación de la red se reutiliza para un problema de resolución. -/
namespace CodexBElBordeEnTodasLasRachas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3200000

theorem tritos (l : 0<m) (v h N : ℕ) :
    ∃ s k, N<s ∧ N≤k ∧ v ≡ s [MOD 3^(h+2)] ∧ 3^m*s=2^k+2 := by
  let b := v+3^(h+2)
  let y := 3^m*b-2
  have a : 3≤3^m := by simpa using (Nat.pow_le_pow_right (by decide : 0<3) l)
  have c : 0<b := by unfold b;positivity
  have f : 3≤3^m*b := a.trans (Nat.le_mul_of_pos_right _ c)
  have u : y+2=3^m*b := Nat.sub_add_cancel (by omega)
  have p : 3∣3^m*b := dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
  have g : y%3≠0 := by omega
  obtain ⟨r,k,t,w,_,e⟩ := apunta g (by decide : 1%3≠0) (m+h+1) N
  refine ⟨v+3^(h+2)*(1+r),k,?_,w,?_,?_⟩
  · have d := Nat.le_mul_of_pos_left (1+r) (show 0<3^(h+2) by positivity)
    omega
  · unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  rw [mul_one,show m+h+1+1=m+(h+2) by omega,pow_add 3 m] at e
  have o : v+3^(h+2)*(1+r)=b+3^(h+2)*r := by unfold b;ring
  rw [o,mul_add,←u,←mul_assoc]
  omega

theorem mueve (l : 0<m) (z h N t : ℕ) :
    ∃ s k, N<s ∧ N≤k ∧ z ≡ 2^t*s [MOD 3^(h+2)] ∧ 3^m*s=2^k+2 := by
  have a := Nat.Coprime.pow t (h+2) (by decide : Nat.Coprime 2 3)
  have b : 1<3^(h+2) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨c,_,v⟩ := Nat.exists_mul_mod_eq_one_of_coprime a b
  have w : 2^t*c ≡ 1 [MOD 3^(h+2)] := by unfold Nat.ModEq;rw [v,Nat.mod_eq_of_lt b]
  obtain ⟨s,k,r,q,g,u⟩ := tritos l (c*z) h N
  refine ⟨s,k,r,q,?_,u⟩
  have f := (w.mul_right z).symm
  rw [one_mul,mul_assoc] at f
  exact f.trans (g.mul_left _)

theorem ubica (t : 2^(16+b)∣a+1) (l : 16+b≤m) (h N : ℕ) :
    ∃ x∈clase a b h, ∃ k, N<x ∧ N≤k ∧ Borde x m k ∧ 2^m∣x+1 := by
  obtain ⟨z,f⟩ := t
  obtain ⟨s,k,y,w,r,u⟩ := mueve (show 0<m by omega) z h (N+a+1) (m-(16+b))
  let x := 2^m*s-1
  have c := Nat.le_mul_of_pos_left s (by positivity : 0<2^m)
  have e : x+1=2^m*s := Nat.sub_add_cancel (by omega)
  have t : a+1 ≡ x+1 [MOD 589824*(2^b*3^h)] := by
    have g := r.mul_left' (2^(16+b))
    rw [←f,←mul_assoc _ _ s,←pow_add,Nat.add_sub_of_le l,←e] at g
    rw [show 589824*(2^b*3^h)=2^(16+b)*3^(h+2) by rw [pow_add,pow_add];ring]
    exact g
  have d := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) t
  obtain ⟨i,p⟩ := (Nat.modEq_iff_dvd' (by omega : a≤x)).mp d
  rw [mul_assoc 589824] at p
  refine ⟨x,⟨i,by omega⟩,k,by omega,by omega,?_,⟨s,e⟩⟩
  unfold Borde
  rw [e,←u,mul_left_comm]

end CodexBElBordeEnTodasLasRachas
#print axioms CodexBElBordeEnTodasLasRachas.tritos
#print axioms CodexBElBordeEnTodasLasRachas.mueve
#print axioms CodexBElBordeEnTodasLasRachas.ubica
