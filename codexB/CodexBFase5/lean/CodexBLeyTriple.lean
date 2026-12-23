import CodexBDensidadTriple

/- Codex B · En densidad se pueden tratar los tres recorridos
   completos como si fueran uno. La comparación es simultánea. -/
namespace CodexBLeyTriple
open Filter Topology CodexBTresReglas CodexBRecorrido CodexBUnionReal
open CodexBCima CodexBLimiteL CodexBDensidadTriple CodexBLeyVuelta
open CodexBLeyClase CodexBMediaComun CodexBDensidad CodexBPeriodicas
variable {r u : ℕ}

def hilo (F : ℕ → ℕ) (x i : ℕ) := F^[i] x
def lectura (s : ℕ → ℕ) (j : ℕ × Bool) := if j.2 then cima (s j.1) else s j.1
def orden (s : ℕ → ℕ) : Forma :=
  ⟨fun i j=>lectura s i≤lectura s j,fun i=>lectura s i%6⟩

def Resultado (Q : ℕ → Prop) (r u : ℕ) (δ : ℝ) :=
    Tendsto (frecuencia Q r u) atTop (𝓝 δ) ∧
      ∀ B μ, Comun B μ → 0<μ → Tendsto (condicionada Q B r u) atTop (𝓝 δ)

def Observa (A : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop) (x : ℕ) :=
  A (hilo J x) (hilo L x) (hilo limite x)

theorem general (A : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop)
    (h : Respeta (fun x=>A (hilo L x) (hilo L x) (hilo L x))) (r : ℕ) (g : 0<u) :
    ∃ δ, Resultado (fun x=>A (hilo L x) (hilo L x) (hilo L x)) r u δ ∧
      Resultado (Observa A) r u δ := by
  obtain ⟨δ,t,w⟩ := CodexBLeyClase.todas h r g
  refine ⟨δ,⟨t,w⟩,juntas h ?_ g t⟩
  intro x _ e
  have a : hilo J x=hilo L x := funext fun i=>(e.2 i).1
  have b : hilo limite x=hilo L x := funext fun i=>(e.2 i).2.symm
  unfold Observa
  rw [a,b]

theorem formas (A : Forma → Forma → Forma → Prop) (r : ℕ) (g : 0<u) :
    ∃ δ, Resultado (fun x=>A (forma x) (forma x) (forma x)) r u δ ∧
      Resultado (Observa (fun a b c=>A (orden a) (orden b) (orden c))) r u δ := by
  refine general (fun a b c=>A (orden a) (orden b) (orden c)) ?_ r g
  intro x y p w
  change A (forma x) (forma x) (forma x) ↔ A (forma y) (forma y) (forma y)
  rw [CodexBLeyVuelta.comun p w]

end CodexBLeyTriple

#print axioms CodexBLeyTriple.general
#print axioms CodexBLeyTriple.formas

