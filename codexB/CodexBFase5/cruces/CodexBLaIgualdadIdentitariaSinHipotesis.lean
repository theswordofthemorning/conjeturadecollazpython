import CodexBElDesplazamientoDelMapaCompleto

/- Codex B · R419. Un encuentro equivale a que la diferencia ponderada sea un entero. Incluye dos posibles escapes y no exige entrar en ciclo. -/
namespace CodexBLaIgualdadIdentitariaSinHipotesis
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3000000

def linea (x y i j n : ℕ) : ℤ := 8^j*3^i*W x n-8^i*3^j*W y n

def cruce (x y i j : ℕ) : ℤ := 8^i*tinta j y-8^j*tinta i x

def Exacta (F : ℕ → ℤ) (A : ℤ) := ∀ n, (8:ℤ)^n∣A-F n

def Entera (F : ℕ → ℤ) := ∃ A, Exacta F A

theorem resta (x y i j n : ℕ) :
    (8:ℤ)^n∣linea x y i j n-cruce x y i j-
      8^(i+j)*(W (iterar i x) n-W (iterar j y) n) := by
  obtain ⟨a,u⟩ := mueve x i n
  obtain ⟨b,v⟩ := mueve y j n
  unfold linea cruce
  rw [pow_add]
  exact ⟨8^j*a-8^i*b,by linear_combination 8^j*u - 8^i*v⟩

theorem traslada (e : Exacta (linea x y i j) A) (n : ℕ) :
    (8:ℤ)^n∣A-cruce x y i j-
      8^(i+j)*(W (iterar i x) n-W (iterar j y) n) := by
  obtain ⟨u,t⟩ := resta x y i j n
  obtain ⟨v,w⟩ := e n
  exact ⟨u+v,by linear_combination t+w⟩

theorem reduce (e : Exacta (linea x y i j) A) (t : A-cruce x y i j=8^(i+j)*B) :
    ∀ n, Desplaza (iterar i x) (iterar j y) n B := by
  intro n
  have h := traslada e (i+j+n)
  rw [t,←mul_sub,pow_add _ (i+j),Int.mul_dvd_mul_iff_left (by positivity)] at h
  rw [desplaza]
  have w (z : ℕ) : (8:ℤ)^n∣W z (i+j+n)-W z n :=
    inicio (corta (derecha z _) (Nat.le_add_left n (i+j))) (derecha z _)
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := w (iterar i x)
  obtain ⟨c,g⟩ := w (iterar j y)
  exact ⟨a+b-c,by linear_combination u+v-g⟩

theorem exacta : Exacta (linea x y i j) A ↔ iterar i x = iterar j y ∧ A=cruce x y i j := by
  constructor
  · intro e
    have w := traslada e (i+j)
    have h := dvd_add w (dvd_mul_right ((8:ℤ)^(i+j)) (W (iterar i x) (i+j)-W (iterar j y) (i+j)))
    rw [sub_add_cancel] at h
    obtain ⟨b,v⟩ := h
    obtain ⟨l,r⟩ := entera (reduce e v)
    rw [l,mul_zero] at v
    exact ⟨r,sub_eq_zero.mp v⟩
  rintro ⟨w,rfl⟩ n
  have h := resta x y i j n
  rw [w,sub_self,mul_zero,sub_zero] at h
  rw [←neg_sub]
  exact dvd_neg.mpr h

theorem encuentro : Entera (linea x y i j) ↔ iterar i x = iterar j y :=
  ⟨fun ⟨_,e⟩=>(exacta.mp e).1,fun t=>⟨_,exacta.mpr ⟨t,rfl⟩⟩⟩

theorem universal : Identicos x y ↔ ∃ i j, Entera (linea x y i j) := by
  rw [CodexBIdentidad.shortcut]
  exact exists_congr fun _=>exists_congr fun _=>encuentro.symm

end CodexBLaIgualdadIdentitariaSinHipotesis
#print axioms CodexBLaIgualdadIdentitariaSinHipotesis.resta
#print axioms CodexBLaIgualdadIdentitariaSinHipotesis.traslada
#print axioms CodexBLaIgualdadIdentitariaSinHipotesis.reduce
#print axioms CodexBLaIgualdadIdentitariaSinHipotesis.exacta
#print axioms CodexBLaIgualdadIdentitariaSinHipotesis.encuentro
#print axioms CodexBLaIgualdadIdentitariaSinHipotesis.universal
