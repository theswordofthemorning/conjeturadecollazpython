import CodexBDensidad
import CodexBCambioClase

/- Codex B · La ley admite pruebas simultáneas sobre todo el orden
   de nombres, alturas, empates y residuos de la vuelta. -/
namespace CodexBLeyVuelta
open Filter Topology CodexBCopia CodexBArbolCima CodexBCierreCima
open CodexBCima CodexBRecorrido CodexBProgresionCopia CodexBPeriodicas CodexBDensidad
open CodexBFila CodexBMarcasAltura
variable {x y b c : ℕ} {f : ℕ → ℕ}

def lee (x : ℕ) (j : ℕ × Bool) := if j.2 then cima (L^[j.1] x) else L^[j.1] x

structure Forma where
  orden : (ℕ × Bool) → (ℕ × Bool) → Prop
  resto : (ℕ × Bool) → ℕ

def forma (x : ℕ) : Forma :=
  ⟨fun i j=>lee x i≤lee x j,fun i=>lee x i%6⟩

theorem nombres (w : Copia b c f) (e : Cierra b x) (s : Cierra c (f x))
    (p : Admite x) (i : ℕ × Bool) :
    Zona b (lee x i) ∧ lee (f x) i=f (lee x i) := by
  obtain ⟨j,v⟩ := i
  obtain ⟨l,t,_⟩ := w.vuelta e s p j
  have a := (dentro e p j).2.1
  cases v
  · exact ⟨a,l⟩
  exact ⟨(w.pico a e).1,t⟩

theorem comun (p : Admite x) (r : Replica x y) : forma x=forma y := by
  obtain ⟨b,c,f,w,e,t,rfl⟩ := r
  have q := nombres w e t p
  unfold forma
  congr 1
  · funext i j
    rw [(q i).2,(q j).2]
    exact propext (w.orden (q i).1 (q j).1).symm
  funext i
  rw [(q i).2]
  have := w.dos (q i).1
  have := w.tres (q i).1
  omega

theorem ley (A : Forma → Prop) (r : ℕ) {u : ℕ} (g : 0<u) :
    ∃ δ : ℝ, Tendsto (frecuencia (fun x=>A (forma x)) r u) atTop (𝓝 δ) ∧
      ∀ k, 0<k → ∀ N, 2^(16225*k)≤N →
        |frecuencia (fun x=>A (forma x)) r u N-δ|≤(2:ℝ)*C r u/2^k := by
  apply CodexBDensidad.ley _ r g
  exact fun _ _ p e=>by rw [comun p e]

def Periodo (x d : ℕ) := 0<d ∧ L^[d] x=x ∧ ∀ j, 0<j → j<d → L^[j] x≠x

theorem exacto (p : Admite x) (r : Replica x y) (d : ℕ) :
    Periodo x d ↔ Periodo y d := by
  have t (j : ℕ) := (periodo r p j).2
  unfold Periodo
  simp only [ne_eq,t]

theorem periodos (A : Set ℕ) (r : ℕ) {u : ℕ} (g : 0<u) :
    ∃ δ : ℝ, Tendsto (frecuencia (fun x=>∃ d∈A, Periodo x d) r u) atTop (𝓝 δ) ∧
      ∀ k, 0<k → ∀ N, 2^(16225*k)≤N →
        |frecuencia (fun x=>∃ d∈A, Periodo x d) r u N-δ|≤(2:ℝ)*C r u/2^k := by
  apply CodexBDensidad.ley _ r g
  intro x y p r
  simp only [exacto p r]

end CodexBLeyVuelta
#print axioms CodexBLeyVuelta.comun
#print axioms CodexBLeyVuelta.ley
#print axioms CodexBLeyVuelta.periodos
