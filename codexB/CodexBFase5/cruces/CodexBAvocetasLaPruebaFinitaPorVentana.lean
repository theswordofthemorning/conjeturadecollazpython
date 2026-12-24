import CodexBAvocetasLaPreguntaPorUnCuartoOrigen

/- Codex B · R787 · Avocetas. Se decide si hay un origen distinto examinando un número finito de pesos y destinos. La búsqueda por intervalos puede acelerar este control literal. -/
namespace CodexBAvocetasLaPruebaFinitaPorVentana
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElRelojMasTemprano (avanza Temprana paso)
open CodexBAvocetasElPesoDeLasDosParejas (ancho limite cambia siguiente)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasLosTresOrigenes (Origen Tres)
open CodexBAvocetasLaPreguntaPorUnCuartoOrigen (Completa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

local instance (d : ℕ) (F : ℕ → ℕ) (p q : ℕ) : Decidable (Par d F p q) :=
  decidable_of_iff (toca d (F p) (F q)=true) (lectura ..)

local instance (K w x : ℕ) : Decidable (Origen K w x) := by
  unfold Origen Destino Dos
  infer_instance

local instance (K w x : ℕ) : Decidable (Tres K w x) := by unfold Tres;infer_instance

def examen (K : ℕ) := (List.range (2*K+10)).all fun w=>
  (List.range (ancho K w)).all fun x=>decide (Origen K w x → Tres K w x)

def tabla (H : ℕ) := (List.range (H+1)).all examen

theorem exacto (K : ℕ) : examen K=true ↔ ∀ w x, Origen K w x → Tres K w x := by
  simp only [examen,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro f w x z
    obtain ⟨_,a,b,t⟩ := z.1
    have c := limite a b t
    exact f w (by omega) x b z
  exact fun f w _ x _=>f w x

theorem correcto (H : ℕ) : tabla H=true ↔ Completa H := by
  simp only [tabla,List.all_eq_true,List.mem_range,exacto,Completa,Nat.lt_succ_iff]

end CodexBAvocetasLaPruebaFinitaPorVentana
#print axioms CodexBAvocetasLaPruebaFinitaPorVentana.exacto
#print axioms CodexBAvocetasLaPruebaFinitaPorVentana.correcto
