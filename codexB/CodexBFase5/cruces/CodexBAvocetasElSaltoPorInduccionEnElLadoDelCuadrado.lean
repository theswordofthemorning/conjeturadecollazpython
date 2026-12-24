import CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones

/- Codex B · R1677 · Avocetas. En cada paso basta excluir las repeticiones ya cubiertas por la inducción. El tramo y los parámetros del recuento se mantienen fijos. -/
namespace CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (anterior cargo balance contiene coste_min tope)
open CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo (citas codigo crece estricta rango_inyectivo dentro cantidad lee)
open CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto (huella recupera reconstruye)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones pares permite cota cuenta)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa final_cualquiera)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (positiva_dif desglose)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (tres altura)
open CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen (admite menor tercio cobra vale)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (interna desigual gasta pierde)
open CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo (por_largo economicas frontera)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (distintas)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana margen)
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)
open CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes (ventana marca gira traslado lee_guia)
open CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso (precio_local fase grupo indice ancho datos empata max_pausas etapa)
open CodexBAvocetasUnLimitePorCadaLugarDeLaGuia (en_grupo sin_duplicados uno)
open CodexBAvocetasContarLasVentanasParaCadaPagoPosible (escasos reserva faltante niveles)
open CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan (corrida recauda techo margen_total)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (maximo)
open CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes (recorta)
open CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones (divisor cuota tasa entera)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef separa izquierda)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco)
open CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo (evita)
open CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes (paga resta)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido obliga)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (mayor)
open CodexBAvocetasDelCuadradoALosDosRelojesSinLimite (limita)

def borde (H L G : ℕ) := (coef H*cuota L G H-1)/divisor L G

theorem necesario (c : Cuadrado J) (l : K≤J+2) (t : K≤H) (p : 1<n)
    (s : 0<G) (z : 3*reducido H+H+1≤2^L) (v : Vuelco K n) :
    n≤borde H L G := by
  obtain ⟨d,u,k,y,a,b,i,g,f,e,w⟩ := v
  have r := obliga (n:=n) (H:=H) ⟨d,u.trans t,k,y.trans t,a,b,i,g,f,e,w⟩
  have h := entera c (u.trans l) (mayor p f i e w) s (by omega : 3*a+d+1≤2^L) i
  have q := separa (y.trans t) (u.trans t) w
  have m := resta (g.trans f) (paga e q)
  have j := Nat.mul_le_mul_left (divisor L G)
    ((Nat.mul_le_mul_right _ (f.trans (Nat.le_add_right ..))).trans m)
  rw [←mul_assoc,mul_left_comm (divisor L G) (coef H)] at j
  have b₁ : 0<coef H := (izquierda H).1
  have j₁ := j.trans_lt (Nat.mul_lt_mul_of_pos_left h b₁)
  rw [←mul_assoc (coef H)] at j₁
  have a₁ := Nat.lt_of_mul_lt_mul_right j₁
  have v₁ : cuota L G d≤cuota L G H := Nat.add_le_add_right (Nat.mul_le_mul_left _ (u.trans t)) _
  have x := a₁.trans_le (Nat.mul_le_mul_left _ v₁)
  rw [borde,Nat.le_div_iff_mul_le (by unfold divisor;positivity),mul_comm n]
  omega

theorem inicial : Cuadrado 0 := by
  intro n _
  apply evita
  rintro ⟨d,a,k,b,x,y,_,_,_,_,w⟩
  simp [show d=0 by omega,show k=0 by omega,peso] at w

theorem sube (v : Tramo N) (s : 0<G) (t : 3*reducido H+H+1≤2^L)
    (u : borde H L G≤N) : Cuadrado H := by
  suffices h : ∀K≤H,Cuadrado K from h H le_rfl
  intro K y
  induction K with
  | zero => exact inicial
  | succ k ih =>
    have a := ih (by omega)
    intro n p
    by_cases g : n≤N
    · exact limita (v n p g) _ _
    exact evita fun w=>g ((necesario a (by omega : k+1≤k+2) y p s t w).trans u)

end CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado
#print axioms CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado.necesario
#print axioms CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado.inicial
#print axioms CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado.sube
