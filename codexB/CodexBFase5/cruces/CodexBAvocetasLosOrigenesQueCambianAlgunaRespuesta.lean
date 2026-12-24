import CodexBAvocetasLaCotaDeTodasLasLlegadasTardias

/- Codex B · R1518 · Avocetas. Para acertar el perfil a todas las fechas basta excluir las llegadas tardías de los primeros H pasos y los orígenes que siguen ganando en H. -/
namespace CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasCuantoPuedeCubrirUnaFamilia (Visitan cubre)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin)
open CodexBAvocetasLaImagenDeBloquesEnteros (mapa)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior (cotas ahorro)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
variable {P R U₀ X₀ Z₀ : Finset ℕ}
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera provisionales errores prueba firme distancia llega)
open CodexBAvocetasLosPrimerosPasosDeVariasOrbitas (tramos esta cuenta)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (anterior)

def Estima (H d n : ℕ) := d<H ∧ Espera d H n

def Riesgo (H N n d : ℕ) :=
  d≤H ∧ n∈provisionales d H N ∧ (d=H ∨ ¬Solo d n)

open Classical in
noncomputable def riesgos (H N : ℕ) :=
  (Ico 1 N).filter (fun n=>∃d,Riesgo H N n d)

open Classical in
theorem alguno (a : Riesgo H N n d) : n∈riesgos H N := by
  have t := (prueba.mp a.2.1).1
  exact mem_filter.mpr ⟨mem_Ico.mpr t,d,a⟩

theorem fuera (p : 0<n) (l : n<N) (t : n∉riesgos H N) (d : ℕ) :
    Estima H d n ↔ Solo d n := by
  constructor
  · rintro ⟨a,h⟩
    by_contra b
    exact t (alguno ⟨a.le,prueba.mpr ⟨⟨p,l⟩,h⟩,Or.inr b⟩)
  intro g
  refine ⟨?_,fun _ c _ _=>g _ c _⟩
  by_contra! u
  exact t (alguno (d:=H) ⟨le_rfl,firme H H N (sin.mpr ⟨⟨p,l⟩,anterior g u⟩),Or.inl rfl⟩)

open Classical in
theorem hecho (t : n∈riesgos H N) : ∃d,Riesgo H N n d :=
  (mem_filter.mp t).2

end CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta
#print axioms CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta.alguno
#print axioms CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta.fuera
#print axioms CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta.hecho
