import CodexBLaRedComoDato
import CodexBRelojesComoDatos
import CodexBBarreraPorDestino

/- Codex B · Un conjunto de datos deliberadamente generoso.
   Se entrega la componente entera de cada posición de la fila,
   con el padre, otro resto a elección y los dos relojes sin tope
   de todos sus miembros. Todos los módulos se fijan de antemano. -/
namespace CodexBRedYDosRelojes
open Filter Topology CodexBDatosPeriodicos CodexBLaRedComoDato
open CodexBDatosEnFilas CodexBLeyUniformeDatos CodexBSeleccionEnCadaClase
open CodexBRelojesComoDatos CodexBBarreraPorDestino CodexBReglasDeDecision
open CodexBDiscrepancia CodexBClaseComun CodexBGrupoLogaritmico
open CodexBMezclaPeriodica (restringe)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {m u z : ℕ}

abbrev Etiqueta := ℕ × ℕ × Par
abbrev Fila := ℕ × (Fin 589824 → Dibujo Etiqueta)
def etiqueta (m x : ℕ) : Etiqueta := (x%589824,x%m,datos x)
def fila (m t : ℕ) : Fila :=
  (t%m,fun r=>red (etiqueta m) (r.val+589824*t))

theorem cada_una (p : 0<m) : Aproximable (red (etiqueta m)) :=
  entera (dos (residuo (by decide : 0<589824)) (dos (residuo p) ambos Prod.mk) Prod.mk)

theorem todas (p : 0<m) : Aproximable (fila m) :=
  dos (residuo p) (conjunto (cada_una p) Fin.val (fun _ : Fin 589824=>589824)) Prod.mk

theorem ley (p : 0<m) : ∃ δ, Ley (fila m) δ ∧
    ∀ z, 0<z → ∀ r u, 0<u → ∀ ε:ℝ, 0<ε →
    ∀ᶠ N in atTop, ∀ A, |dentro (fila m) (sobre (Clase z) r u) A N-δ A|<ε := by
  obtain ⟨δ,q⟩ := existe (todas p)
  refine ⟨δ,q,fun z a r u l ε e=>?_⟩
  obtain ⟨μ,b,g⟩ := positiva a
  exact condicionada (todas p) q (restringe b r l) g e

theorem uniforme (h : ¬Collatz) (a : 0<z) :
    ∃ η:ℝ, 0<η ∧ ∀ m, 0<m → ∀ r u, 0<u → ∀ᶠ N in atTop, ∀ A,
      η<coste (fila m) (sobre (Clase z) r u) A N ∧
      η<coste (fila m) (sobre (SeUne z) r u) A N := by
  obtain ⟨η,e,g⟩ := doble h a
  exact ⟨η,e,fun _ p r u l=>g r u l _ _ (todas p)⟩

theorem equivale (p : 0<m) (a : 0<z) (r : ℕ) (l : 0<u) :
    (Collatz ↔ Distingue (fila m) (sobre (Clase z) r u)) ∧
    (Collatz ↔ Distingue (fila m) (sobre (SeUne z) r u)) :=
  criterio (todas p) a r l

end CodexBRedYDosRelojes

#print axioms CodexBRedYDosRelojes.cada_una
#print axioms CodexBRedYDosRelojes.todas
#print axioms CodexBRedYDosRelojes.ley
#print axioms CodexBRedYDosRelojes.uniforme
#print axioms CodexBRedYDosRelojes.equivale
