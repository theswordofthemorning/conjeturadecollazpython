import CodexBAvocetasUnaPalabraQueReuneLosRestos

/- Codex B · R903 · Avocetas. Para el nivel D igual a 3^(w+1) hay un bit que coincide con toda la fila de restos 1 módulo tres salvo en a lo sumo 13w veces la cantidad de traslaciones fallidas. -/
namespace CodexBAvocetasLaRespuestaMinoritaria
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

open CodexBAvocetasElPrecioDeCambiarUnBit (dif toma dos tres triangulo tres_copias inyecta dos_potencias)

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos representante mitad escala vuelta uno ajeno impar_D datos proyecta final colision)

open CodexBAvocetasElPrecioDeLasDuplicaciones (precio)

open CodexBAvocetasCadaDestinoRecibeTresEntradas (origenes queda suma)
variable {G : ℕ → ℕ}

open CodexBAvocetasUnaLetraConCosteMedio (coste elige)
variable {l : List ℕ}

open CodexBAvocetasUnaPalabraQueReuneLosRestos (recorre palabra reune)

def otros (D : ℕ) (f : Fila) (b : Bool) := (unos D).filter fun x=>f x≠b

theorem minoria (u : Respeta f) (w : ℕ) :
    ∃ b, (otros (3^(w+1)) f b).card≤13*w*(ajenos (3^(w+1)) f).card := by
  obtain ⟨l,c,_,h⟩ := palabra u (le_refl w)
  have d : 1<3^(w+1) := one_lt_pow₀ (by decide) (by omega)
  have p : 1∈unos (3^(w+1)) := uno.mpr ⟨d,by decide⟩
  refine ⟨f (recorre (3^(w+1)) l 1),le_trans ?_ h⟩
  apply card_le_card
  intro x a
  obtain ⟨r,t⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨r,?_⟩
  dsimp only
  rw [reune c r p]
  exact t

theorem abarca {b : Bool} {a : ℕ → ℕ}
    (h : ∀ x∈S, a x<D) (p : ∀ x∈S, a x%3=1) (v : ∀ x∈S, f (a x)≠b)
    (i : ∀ x∈S, ∀ y∈S, a x=a y → x=y) : S.card≤(otros D f b).card := by
  exact inyecta i fun x t=>mem_filter.mpr ⟨uno.mpr ⟨h x t,p x t⟩,v x t⟩

end CodexBAvocetasLaRespuestaMinoritaria
#print axioms CodexBAvocetasLaRespuestaMinoritaria.minoria
#print axioms CodexBAvocetasLaRespuestaMinoritaria.abarca
