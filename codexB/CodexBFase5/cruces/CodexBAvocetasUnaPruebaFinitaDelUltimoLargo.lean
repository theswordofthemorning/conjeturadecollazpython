import CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia

/- Codex B · R1757 · Avocetas. Se comprueba el testigo, una banda de largos y la lista vacía final. -/
namespace CodexBAvocetasUnaPruebaFinitaDelUltimoLargo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad ultimo)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay domina_coste)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (total gasto avanza)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (cargo)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (mirar correcto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras (paso_guia impar potencia nuevo sube cobro)
open CodexBAvocetasElBitSiguienteDeCadaRepresentante (Nodo estado rama bit)
open CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado (avanza_nodo inicial)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (Vivo lee lista hasta conserva)
open CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores (Menor Cerrada todas)
open CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo (guia posicion ganador maximo)
open CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia (medida delta cierta juicio Condicion equivalente relaja)

def prueba (b : Bool) (ω : ℚ) (M K H E : ℕ) :=
  (lista M K H).all fun y=>(List.range (E-H)).all fun j=> !(juicio b ω (H+j) y)

def Ultima (b : Bool) (ω : ℚ) (M h : ℕ) :=
  (∃y,1<y ∧ y≤M ∧ ∃d,h=d+2 ∧ Condicion b ω d y) ∧
    ∀z,1<z → z≤M → ∀d,Condicion b ω d z → d+2≤h

theorem fuera {b : Bool} (u : prueba b ω M K H E=true)
    (w : M<2^H) (t : 18*ω≤(K:ℚ)+1) (p : y≤M)
    (v : Condicion b ω d y) (l : H≤d) : E≤d := by
  by_contra! a
  have f := List.all_eq_true.mp u y (todas p w l t (relaja v))
  have e := List.all_eq_true.mp f (d-H) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le l,(equivalente ..).mpr v] at e
  contradiction

theorem certifica {b : Bool} (p : 1<y) (q : y≤M)
    (h : juicio b ω i y=true) (w : M<2^(i+1))
    (t : 18*ω≤(K:ℚ)+1) (s : K≤3)
    (r : prueba b ω M K (i+1) E=true)
    (l : M<2^E) (z : lista M 3 E=[]) : Ultima b ω M (i+2) := by
  refine ⟨⟨y,p,q,i,rfl,(equivalente ..).mp h⟩,?_⟩
  intro x _ a d u
  by_contra! e
  have c := fuera r w t a u (by omega)
  have g : (K:ℚ)≤3 := by exact_mod_cast s
  have f := todas a l c (show 18*ω≤((3:ℕ):ℚ)+1 by norm_num;linarith only [g,t]) (relaja u)
  rw [z] at f
  contradiction

end CodexBAvocetasUnaPruebaFinitaDelUltimoLargo
#print axioms CodexBAvocetasUnaPruebaFinitaDelUltimoLargo.fuera
#print axioms CodexBAvocetasUnaPruebaFinitaDelUltimoLargo.certifica
