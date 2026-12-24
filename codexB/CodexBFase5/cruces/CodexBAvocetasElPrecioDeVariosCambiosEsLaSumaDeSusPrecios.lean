import CodexBAvocetasDosListasDeCambiosDanRestosDistintos

/- Codex B · R1721 · Avocetas. Las pérdidas de los cambios interiores se suman sin términos de interacción y sin modificar el peso al final. -/
namespace CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas uno)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia salto todas)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones)
open CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo (economicas frontera)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {S U : Finset ℕ} {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores (Admisible marca perfil desplaza posible)
open CodexBAvocetasDosListasDeCambiosDanRestosDistintos (Cambios crea previa identifica)

theorem por_marca (h : Extrema (d+1) x) (g : Admisible d S)
    (p : Cambios d S y) (l : i<d+1) :
    diferencia (i+1) x y=if i∈S then 4*fase i/3 else 0 := by
  have e := p (i+1) (by omega)
  rw [perfil,ite_eq_left (by omega),marca] at e
  split
  next t =>
    rw [ite_eq_left t] at e
    rw [salto h.1 (g i t).2 l e,inversa,h.1 i l.le,fase,factor]
  next t =>
    rw [ite_eq_right t,add_zero] at e
    rw [diferencia,inversa,inversa,e,h.1 (i+1) (by omega),sub_self]

theorem ultima (h : Extrema (d+1) x) (p : Cambios d S y) :
    peso (d+2) x=peso (d+2) y := by
  rw [partes,h.1 _ le_rfl,h.2,p _ le_rfl,perfil,ite_eq_right (by omega)]

theorem aditiva (h : Extrema (d+1) x) (g : Admisible d S)
    (p : Cambios d S y) :
    coste (d+2) x-coste (d+2) y=∑i ∈ S,fase i/3 := by
  have c := todas (d+2) x y
  have u : diferencia (d+2) x y=0 := by
    rw [diferencia,inversa,inversa,ultima h p,sub_self]
  have w : diferencia 0 x y=0 := by simp [diferencia,inversa,peso]
  have f : (range (d+1)).filter (fun i=>i∈S)=S := by
    ext i
    rw [mem_filter,mem_range]
    exact ⟨And.right,fun t=>⟨Nat.lt_succ_of_lt (g i t).1,t⟩⟩
  have v : (∑i ∈ range (d+1),diferencia (i+1) x y)=4*∑i ∈ S,fase i/3 := by
    rw [sum_congr rfl (fun i t=>por_marca h g p (mem_range.mp t)),←sum_filter,f,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [u,sub_zero,sum_range_succ',w,add_zero,v] at c
  linarith only [c]

end CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios
#print axioms CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios.por_marca
#print axioms CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios.ultima
#print axioms CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios.aditiva
