import CodexBAvocetasUnTestEnUnSoloResto

/- Codex B · R986 · Avocetas. En una sola altura basta resolver la lista de un único resto unitario cuya longitud se fija de antemano. El resto puede elegirse después de conocer la altura. Basta la primera pareja. -/
namespace CodexBAvocetasCualquierPrefijoTernario
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElCambioQueSeElige (par interior activa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta inversa)
open CodexBAvocetasElRestoQueSobrevive (En Viva)
open CodexBAvocetasTodoRestoEnCadaAlturaGrande (simultaneas)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasElAmarreHastaVeinteVecesD (criterio)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasCertificado (lectura)
open IgualdadIdentitaria (Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ}
open CodexBAvocetasLasColumnasDeUnSoloResto (residuo columna resto unico unidad cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (total unicas coloca)
variable {P : ℕ → ℕ → ℕ → Bool}
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee pasa reduce encuentra)
def Uno (P : ℕ → ℕ → ℕ → Bool) (a l : ℕ) :=
  ∀ H, ∃ t≥H, ∃ q, prueba P a l t q=true

def Libre (P : ℕ → ℕ → ℕ → Bool) (l : ℕ) :=
  ∀ H, ∃ t≥H, ∃ a<3^l, a%3≠0 ∧ ∃ q, prueba P a l t q=true

theorem fija (v : 0<l) (p : a%3≠0) (g : Collatz) : Uno dos a l := by
  intro H
  obtain ⟨w,b,q,h⟩ := criterio.mp g (l+H)
  rw [←Nat.add_sub_of_le (by omega : l≤w)] at h
  exact ⟨w-l,by omega,q,pasa v p h⟩

theorem basta (v : 0<l) (h : Libre pareja l) : Collatz := by
  by_contra g
  obtain ⟨H,t⟩ := simultaneas g l (3^l)
  obtain ⟨w,d,a,r,p,q,c⟩ := h H
  obtain ⟨j,x,i,y,b⟩ := encuentra v (t (l+w) (by omega) a r p)
  exact Bool.false_ne_true ((b q).symm.trans ((lee ..).mp c j x i y))

theorem elegido (v : 0<l) (r : a<3^l) (p : a%3≠0) :
    (Collatz ↔ Uno dos a l) ∧ (Collatz ↔ Uno pareja a l) := by
  have h : Uno dos a l → Uno pareja a l := by
    intro t H
    obtain ⟨w,b,q,u⟩ := t H
    exact ⟨w,b,q,reduce u⟩
  have b : Uno pareja a l → Collatz := by
    intro t
    apply basta v
    intro H
    obtain ⟨w,d,u⟩ := t H
    exact ⟨w,d,a,r,p,u⟩
  exact ⟨⟨fija v p,fun c=>b (h c)⟩,⟨fun g=>h (fija v p g),b⟩⟩

theorem alguno (v : 0<l) :
    (Collatz ↔ Libre dos l) ∧ (Collatz ↔ Libre pareja l) := by
  have h : Libre dos l → Libre pareja l := by
    intro t H
    obtain ⟨w,b,a,r,p,q,u⟩ := t H
    exact ⟨w,b,a,r,p,q,reduce u⟩
  have b : Collatz → Libre dos l := by
    intro g H
    obtain ⟨w,d,u⟩ := fija v (by decide : 1%3≠0) g H
    exact ⟨w,d,1,one_lt_pow₀ (by decide) v.ne',by decide,u⟩
  exact ⟨⟨b,fun c=>basta v (h c)⟩,⟨fun g=>h (b g),basta v⟩⟩

end CodexBAvocetasCualquierPrefijoTernario
#print axioms CodexBAvocetasCualquierPrefijoTernario.fija
#print axioms CodexBAvocetasCualquierPrefijoTernario.basta
#print axioms CodexBAvocetasCualquierPrefijoTernario.elegido
#print axioms CodexBAvocetasCualquierPrefijoTernario.alguno
