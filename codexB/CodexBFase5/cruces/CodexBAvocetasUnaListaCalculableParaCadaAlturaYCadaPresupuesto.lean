import CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado

/- Codex B · R1753 · Avocetas. La exploración de los bits sólo prolonga orígenes firmes dentro de los límites de gasto y tamaño. Ningún candidato queda fuera. -/
namespace CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto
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

def Vivo (M K : ℕ) (c : Nodo) := c.resto≤M ∧ c.dos≤c.tres ∧ c.fichas≤K

instance (M K : ℕ) (c : Nodo) : Decidable (Vivo M K c) := by unfold Vivo;infer_instance

def lee (M K : ℕ) : ℕ → Nodo → List ℕ
  | 0,c => if Vivo M K c then [c.resto] else []
  | d+1,c => if Vivo M K c then lee M K d (rama c 0) ++ lee M K d (rama c 1) else []

def lista (M K d : ℕ) := lee M K d ⟨1,1,0,0,1,0⟩

theorem hasta (l : i≤j) (x y : ℕ) : total i x y≤total j x y :=
  sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _=>Nat.zero_le _

theorem vivo (p : y≤M) (v : Previa (d+1) y) (f : total d x y≤K)
    (l : i≤d) : Vivo M K (estado i x y) :=
  ⟨(Nat.mod_le ..).trans p,v i (by omega),(hasta l ..).trans f⟩

theorem baja (p : y≤M) (w : y<2^d) (h : Ras d x) (v : Previa (d+1) y)
    (f : total d x y≤K) (z : i+k=d) : y∈lee M K k (estado i x y) := by
  induction k generalizing i with
  | zero =>
    rw [add_zero] at z
    subst i
    rw [lee,ite_eq_left (vivo p v f le_rfl)]
    exact List.mem_singleton.mpr (Nat.mod_eq_of_lt w).symm
  | succ k ih =>
    rw [lee,ite_eq_left (vivo p v f (by omega)),List.mem_append]
    obtain ⟨b,t,e⟩ := bit i y
    have u : Ras (i+1) x := fun j l=>h j (by omega)
    have g := ih (i:=i+1) (by omega)
    rw [←avanza_nodo u e] at g
    rcases (by omega : b=0 ∨ b=1) with rfl|rfl
    · exact Or.inl g
    exact Or.inr g

theorem conserva (p : y≤M) (w : y<2^d) (h : Ras d x) (v : Previa (d+1) y)
    (f : total d x y≤K) : y∈lista M K d := by
  have t := baja p w h v f (zero_add d)
  rw [inicial] at t
  exact t

end CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto
#print axioms CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto.hasta
#print axioms CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto.vivo
#print axioms CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto.baja
#print axioms CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto.conserva
