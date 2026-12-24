import CodexBAvocetasLasParejasDelArbol

/- Codex B · R990 · Avocetas. A altura fija hay un plazo común para la primera pareja del resto si y sólo si cada respuesta invariante es constante en los vértices de su progresión. -/
namespace CodexBAvocetasElPlazoDeLaProgresion
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaPosicionDistinta (tres)
open CodexBAvocetasLasColumnasDeUnSoloResto (residuo columna resto unico unidad cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (total unicas coloca)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ} {f g : Fila}
open CodexBAvocetasLosVerticesDelArbol (Aristas Vertices baja de_vertices misma)
open CodexBAvocetasElArbolDeUnaProgresion (arbol)
open CodexBAvocetasCuantasColumnasTieneUnResto (coloca)
open CodexBAvocetasUnaCadenaPeriodicaForzada (altura)
open CodexBAvocetasPreguntas (marca conserva si)
open CodexBAvocetasCertificado (lectura)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (encuentro)
open CodexBPendientesImpares (Cita)
open IgualdadIdentitaria (Identicos identicos_refl)
open CodexBIdentidad (shortcut)
open CodexBAvocetasLasParejasDelArbol (Coinciden cambia traduce exacta)
theorem separa (x y : ℕ) : (∀ f, Respeta f → f x=f y) ↔ Identicos x y := by
  constructor
  · intro g
    apply (si x y).mp
    rw [←g _ (conserva x)]
    exact (si x x).mpr (identicos_refl x)
  exact fun h _ u=>u h

theorem maximo (D N : ℕ) : ∃ q, ∀ r≤N, 0<r →
    Identicos (4*r-1) (4*(r+D)-1) → Cita q (4*r-1) (4*(r+D)-1) := by
  induction N with
  | zero =>
    refine ⟨0,?_⟩
    intro r t p
    omega
  | succ N ih =>
    obtain ⟨q,t⟩ := ih
    by_cases a : Identicos (4*(N+1)-1) (4*((N+1)+D)-1)
    · obtain ⟨i,j,e⟩ := (shortcut ..).mp a
      refine ⟨q+i+j,?_⟩
      intro r v p h
      by_cases b : r=N+1
      · subst r;exact ⟨i,by omega,j,by omega,e⟩
      exact amplia (t r (by omega) p h) (by omega)
    exact ⟨q,fun r v p h=>t r (by
      by_contra! b
      have z : r=N+1 := by omega
      exact a (z ▸ h)) p h⟩

theorem fuerza (v : 0<l) (p : a%3≠0) (r : prueba pareja a l t q=true) (u : Respeta f) :
    Vertices (h f) a l t := by
  apply (exacta u v p).mp
  intro j b i d
  have g := (cabe v p b d).1
  rw [←seis u g,←seis u (by positivity)]
  exact u (encuentro ((lectura ..).mp ((lee ..).mp r _ b _ d)))

theorem destino (v : 0<l) (p : a%3≠0) :
    (∃ q, prueba pareja a l t q=true) ↔ ∀ f, Respeta f → Vertices (h f) a l t := by
  constructor
  · rintro ⟨q,r⟩ f u
    exact fuerza v p r u
  intro d
  obtain ⟨q,z⟩ := maximo (3^(l+t)) (2*3^(l+t))
  refine ⟨q,(lee ..).mpr ?_⟩
  intro j b i e
  obtain ⟨g,h⟩ := cabe v p b e
  apply (lectura ..).mpr
  apply z _ h.le g
  apply (separa ..).mp
  intro f u
  rw [seis u g,seis u (by positivity)]
  exact (exacta u v p).mpr (d f u) j b i e

end CodexBAvocetasElPlazoDeLaProgresion
#print axioms CodexBAvocetasElPlazoDeLaProgresion.separa
#print axioms CodexBAvocetasElPlazoDeLaProgresion.maximo
#print axioms CodexBAvocetasElPlazoDeLaProgresion.fuerza
#print axioms CodexBAvocetasElPlazoDeLaProgresion.destino
