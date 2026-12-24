import CodexBElMinimoEntreDosRamas

/- Codex B · R439. Un vértice común basta, aunque sea de un escape. Para olvidar el desfase sólo se exige que ninguna posición previa al vértice se repita en el futuro. -/
namespace CodexBLasUvesAntesDeTodaVuelta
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
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa parte)
open CodexBLaEntradaPorElCuatro (Entrada)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num)
open CodexBLosTritosLeenHaciaAtras (ultima atras prefijo sufijo)
open CodexBLaIgualdadIdentitariaSinHipotesis (cruce)
open CodexBElRelojDeDosViajeros (PrimeraV centro)
open CodexBElDenominadorExactoDeUnaUve (certificado)
open CodexBCuantosPasosSeCancelan (recta tritos misma cancela cola)
open CodexBUnaCoordenadaParaTodasLasUves (clave junta equivale misma_capa uve ramas cambio_escala)
open CodexBElArbolDeLosNumeradores (etiqueta numeradores trunca retrocede)
open CodexBTriangulacionPorCapas (ultimo juntos bifurca paso_atras triangula)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun lleva alinea minima acorta corte)
open CodexBOrdenPorTritosDesdeLaRaiz (camino Orden Comparte entre pega vecinos)
open CodexBTodasLasParejasPorLosVecinos (cadena par)
open CodexBElMinimoEntreDosRamas (Lista Cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

def SinVuelta (x d : ℕ) :=
  ∀ a<d, ∀ b, a<b → iterar a x≠iterar b x

theorem previas (e : Entrada x i) : SinVuelta x i := by
  intro a w b l h
  have t := alinea e e h
  omega

theorem libre (e : ∀ n, Distintos x n) (i : ℕ) : SinVuelta x i :=
  fun a _ b l=>e b a b l le_rfl

theorem dos_rutas (g : iterar i x = iterar j y) (w : iterar a x = iterar b y) :
    iterar (a+(j-b)) x = iterar (i+(b-j)) x := by
  rw [sumar a,sumar i,w,g,←sumar,←sumar,show b+(j-b)=j+(b-j) by omega]

theorem desigual (h : SinVuelta x i) (g : iterar i x = iterar j y)
    (w : iterar a x = iterar b y) : i-a≤j-b := by
  by_contra! t
  exact h _ (by omega) _ (by omega) (dos_rutas g w)

theorem alinea (h : SinVuelta x i) (l : SinVuelta y j)
    (g : iterar i x = iterar j y) (w : iterar a x = iterar b y) : i-a=j-b :=
  le_antisymm (desigual h g w) (desigual l g.symm w.symm)

theorem minima (g : SinVuelta x i) (t : SinVuelta y j) (h : i≤H) (l : j≤H)
    (w : iterar i x = iterar j y) (v : u ≤ i) (z : u≤j) :
    Comun x y (i-u) (j-u) ↔ junta H x i y j u ∧
      ∀ k, k ≤ i → k≤j → junta H x i y j k → k≤u := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(uve h l v z w).mpr a,?_⟩
    intro k p q s
    have e := b _ _ ((uve h l p q w).mp s)
    omega
  rintro ⟨a,b⟩
  refine ⟨(uve h l v z w).mp a,?_⟩
  intro p q e
  have r := alinea g t w e
  by_cases y₀ : i-p=0
  · omega
  have f : junta H x i y j (i-p) := by
    rw [uve h l (by omega) (by omega) w,show i-(i-p)=p by omega,show j-(i-p)=q by omega]
    exact e
  have c := b _ (by omega) (by omega) f
  omega

theorem desfase_unico (e : ∀ n, Distintos x n) (g : iterar i x = iterar j y)
    (w : iterar a x = iterar b y) : i+b=j+a := by
  have k := dos_rutas g w
  rcases lt_trichotomy (a+(j-b)) (i+(b-j)) with l|l|l
  · exact (e _ _ _ l le_rfl k).elim
  · omega
  exact (e _ _ _ l le_rfl k.symm).elim

end CodexBLasUvesAntesDeTodaVuelta
#print axioms CodexBLasUvesAntesDeTodaVuelta.previas
#print axioms CodexBLasUvesAntesDeTodaVuelta.libre
#print axioms CodexBLasUvesAntesDeTodaVuelta.dos_rutas
#print axioms CodexBLasUvesAntesDeTodaVuelta.desigual
#print axioms CodexBLasUvesAntesDeTodaVuelta.alinea
#print axioms CodexBLasUvesAntesDeTodaVuelta.minima
#print axioms CodexBLasUvesAntesDeTodaVuelta.desfase_unico
