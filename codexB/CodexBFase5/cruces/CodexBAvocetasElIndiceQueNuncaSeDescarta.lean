import CodexBAvocetasElMenorPuntoDisponible

/- Codex B · R1358 · Avocetas. El origen seleccionado por la coordenada mínima permanece en el árbol a toda altura. -/
namespace CodexBAvocetasElIndiceQueNuncaSeDescarta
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
open CodexBAvocetasElMenorPuntoDisponible (Minimo candidato elige acotado)

def Permanente (x : ℕ) := ∀d,Elegida d x

theorem gana (p : 0<n) (v : Libre n) (h : Minimo n x)
    (t : k≤d) (a : iterar k y=iterar d x) :
    2^d*3^peso k y≤2^k*3^peso d x := by
  have b : Alcanza x y := ⟨d,k,t,a⟩
  have u := positiva_x p h.1
  have q := hereda v (misma_clase h.1)
  exact (compara u q (positiva_x u b) a).mp (h.2 y (encadena h.1 b)).1

theorem permanece (p : 0<n) (v : Libre n) (h : Minimo n x) : Permanente x := by
  intro d
  refine ⟨fun k t y a=>gana p v h t a,?_⟩
  intro y a e
  have b : Alcanza x y := ⟨d,d,le_rfl,e⟩
  have u := positiva_x p h.1
  have q := hereda v (misma_clase h.1)
  have t := misma u q (positiva_x u b) e
  have g : escala y d=escala x d := by rw [escala,escala,a]
  rw [g] at t
  have r := mul_right_cancel₀ (positiva x d).ne' t
  exact (h.2 y (encadena h.1 b)).2 r.symm

theorem extrae (p : 0<n) (v : Libre n) :
    ∃x, 0<x ∧ Alcanza n x ∧ Permanente x ∧ (x:ℝ)≤n*Real.exp (79/3) := by
  obtain ⟨x,h⟩ := elige p v
  exact ⟨x,positiva_x p h.1,h.1,permanece p v h,acotado p v h⟩

end CodexBAvocetasElIndiceQueNuncaSeDescarta
#print axioms CodexBAvocetasElIndiceQueNuncaSeDescarta.gana
#print axioms CodexBAvocetasElIndiceQueNuncaSeDescarta.permanece
#print axioms CodexBAvocetasElIndiceQueNuncaSeDescarta.extrae
