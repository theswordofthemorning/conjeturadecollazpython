import CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso

/- Codex B · R1673 · Avocetas. Al agrupar las ventanas de poco gasto por el lugar de su guía, las visitas distintas caben entre las palabras con dos conjuntos como código. -/
namespace CodexBAvocetasUnLimitePorCadaLugarDeLaGuia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R S U V W X Y Z : ℕ}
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

theorem en_grupo (u : j ∈ indice d L G x y k r) :
    j ∈ grupo d L G x y k ∧ fase L x j=r :=
  mem_filter.mp u

theorem sin_duplicados (c : Cuadrado d) (p : 1<y) (v : Previa (d+2) y)
    {s : Finset ℕ} (t : ∀j ∈ s,j+1≤d) :
    (s.image fun j=>iterar (j+1) y).card=s.card := by
  apply card_image_iff.mpr
  intro i a j b e
  have f := t i a
  have g := t j b
  rcases lt_trichotomy i j with q|q|q
  · exact (distintas c p v (by omega : i+1<j+1) (by omega) (by omega) e).elim
  · exact q
  exact (distintas c p v (by omega : j+1< i+1) (by omega) (by omega) e.symm).elim

theorem uno (c : Cuadrado d) (p : 1<y) (h : Ras d x) (v : Previa (d+2) y)
    (t : 3*y+(d+2)+1≤2^L) (u : k<G) (r : ℕ) :
    (indice d L G x y k r).card≤opciones (ancho L) k := by
  rcases eq_empty_or_nonempty (indice d L G x y k r) with f|⟨i,f⟩
  · rw [f,card_empty]
    exact Nat.zero_le _
  obtain ⟨a,b⟩ := en_grupo f
  have g := (datos a).1
  have l : ∀j ∈ indice d L G x y k r,j+1≤d := by
    intro j e
    have := (datos (en_grupo e).1).1
    omega
  rw [←sin_duplicados c p v l]
  apply cuenta (max_pausas h g)
  intro z q
  obtain ⟨j,e,rfl⟩ := mem_image.mp q
  obtain ⟨s,w⟩ := en_grupo e
  have m := (datos s).1
  obtain ⟨a₁,b₁⟩ := empata h v u s
  obtain ⟨a₂,b₂⟩ := lee_guia h v m g a₁ (w.trans b.symm)
  exact ⟨(altura v (by omega : j+1<d+2) (a₁.symm.trans (h _ (by omega)))).trans_le t,
    a₂,b₂.trans_le b₁⟩

end CodexBAvocetasUnLimitePorCadaLugarDeLaGuia
#print axioms CodexBAvocetasUnLimitePorCadaLugarDeLaGuia.en_grupo
#print axioms CodexBAvocetasUnLimitePorCadaLugarDeLaGuia.sin_duplicados
#print axioms CodexBAvocetasUnLimitePorCadaLugarDeLaGuia.uno
