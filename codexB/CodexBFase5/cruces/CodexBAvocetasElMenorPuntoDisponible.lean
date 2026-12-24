import CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias

/- Codex B · R1357 · Avocetas. En una órbita sin repetición, los candidatos a mejorar la coordenada forman un conjunto finito. -/
namespace CodexBAvocetasElMenorPuntoDisponible
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (arbol caracteriza)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasSetentaYNueveParaLosReciprocos (total)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans)
open CodexBIdentidad (shortcut)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala normal positiva inicio cociente cola base sube)
open CodexBAvocetasElProductoNormalizadoDePerdices (cota)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto limite cotas positivo)
open CodexBAvocetasCompararDosCoordenadasPorUnaLlegada (hereda misma compara)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x limite_x)

def Minimo (n x : ℕ) := Alcanza n x ∧ ∀y, Alcanza n y →
    punto x≤punto y ∧ (punto x=punto y → x≤y)

theorem candidato (p : 0<n) (v : Libre n) :
    ∃x, Alcanza n x ∧ ∀y, Alcanza n y → punto x≤punto y := by
  classical
  obtain ⟨m,h⟩ := exists_nat_gt (punto n)
  let s := (range m).filter (Alcanza n)
  have t : n∈s :=
    mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast ((cotas p v).1.trans_lt h)),refl n⟩
  obtain ⟨x,u,a⟩ := exists_min_image s punto ⟨n,t⟩
  refine ⟨x,(mem_filter.mp u).2,fun y b=>?_⟩
  rcases lt_or_ge y m with l|l
  · exact a _ (mem_filter.mpr ⟨mem_range.mpr l,b⟩)
  exact (a n t).trans (h.le.trans ((by exact_mod_cast l : (m:ℝ)≤y).trans (limite_x p v b)))

theorem elige (p : 0<n) (v : Libre n) : ∃x, Minimo n x := by
  classical
  obtain ⟨x,b,u⟩ := candidato p v
  have h : ∃y, Alcanza n y ∧ punto y=punto x := ⟨x,b,rfl⟩
  obtain ⟨a,e⟩ := Nat.find_spec h
  refine ⟨Nat.find h,a,fun y t=>⟨e.le.trans (u y t),?_⟩⟩
  intro g
  exact Nat.find_min' h ⟨t,g.symm.trans e⟩

theorem acotado (p : 0<n) (v : Libre n) (a : Minimo n x) :
    (x:ℝ)≤n*Real.exp (79/3) :=
  (limite_x p v a.1).trans ((a.2 n (refl n)).1.trans (cotas p v).2)

end CodexBAvocetasElMenorPuntoDisponible
#print axioms CodexBAvocetasElMenorPuntoDisponible.candidato
#print axioms CodexBAvocetasElMenorPuntoDisponible.elige
#print axioms CodexBAvocetasElMenorPuntoDisponible.acotado
