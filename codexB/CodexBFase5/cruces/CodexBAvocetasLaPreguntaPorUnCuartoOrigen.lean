import CodexBAvocetasLosTresOrigenes

/- Codex B · R786 · Avocetas. La clasificación por tres familias hasta una altura se reduce exactamente a excluir nacimientos distintos. El criterio deja libre el número de impares. -/
namespace CodexBAvocetasLaPreguntaPorUnCuartoOrigen
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElRelojMasTemprano (avanza Temprana paso)
open CodexBAvocetasElPesoDeLasDosParejas (ancho limite cambia siguiente)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasLosTresOrigenes (Origen Tres tres unidad)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Reconoce : ℕ → ℕ → ℕ → Prop
  | 0,w,x => Tres 0 w x
  | K+1,w,x => Tres (K+1) w x ∨ Reconoce K (w+x%2) (T x)

def Completa (H : ℕ) := ∀ K≤H, ∀ w x, Origen K w x → Tres K w x

variable {K w x H n p q : ℕ} {F : ℕ → ℕ}

theorem alza (h : Par n (avanza 1 F) p q) : Par (n+1) F p q := by
  obtain ⟨a,l,b,g,e⟩ := h
  refine ⟨a+1,by omega,b+1,by omega,?_⟩
  simpa only [avanza,iterar] using e

theorem sube (u : x%3≠0) (l : 0<x) (v : x<ancho (K+1) w)
    (e : Destino K (w+x%2) (T x)) : Destino (K+1) w x := by
  refine ⟨u,l,v,?_⟩
  have a := e.2.2.2
  rw [←cambia] at a
  rw [show K+1+4=K+4+1 by omega]
  rcases a with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩
  · exact Or.inl ⟨alza b,alza c⟩
  · exact Or.inr (Or.inl ⟨alza b,alza c⟩)
  exact Or.inr (Or.inr ⟨alza b,alza c⟩)

theorem suficiente (u : x%3≠0) (l : 0<x) (v : x<ancho K w) (e : Reconoce K w x) :
    Destino K w x := by
  induction K generalizing w x with
  | zero => exact (tres e).1
  | succ K ih =>
    rw [Reconoce] at e
    rcases e with t|t
    · exact (tres t).1
    obtain ⟨a,b⟩ := siguiente l v
    exact sube u l v (ih (unidad u) a b t)

theorem necesaria (f : Completa H) (h : K≤H) (e : Destino K w x) : Reconoce K w x := by
  induction K generalizing w x with
  | zero => exact f 0 h w x ⟨e,Or.inl rfl⟩
  | succ K ih =>
    rw [Reconoce]
    by_cases t : Destino K (w+x%2) (T x)
    · exact Or.inr (ih (by omega) t)
    exact Or.inl (f _ h w x ⟨e,Or.inr t⟩)

theorem equivalencia (H : ℕ) :
    Completa H ↔ ∀ K≤H, ∀ w x, Destino K w x → Reconoce K w x := by
  constructor
  · exact fun f _ h _ _ e=>necesaria f h e
  intro g K h w x e
  have a := g K h w x e.1
  cases K with
  | zero => exact a
  | succ K =>
    rw [Reconoce] at a
    by_contra! t
    obtain ⟨u,l,v,_⟩ := e.1
    obtain ⟨b,c⟩ := siguiente l v
    exact (e.2.resolve_left (by omega)) (suficiente (unidad u) b c (a.resolve_left t))

end CodexBAvocetasLaPreguntaPorUnCuartoOrigen
#print axioms CodexBAvocetasLaPreguntaPorUnCuartoOrigen.alza
#print axioms CodexBAvocetasLaPreguntaPorUnCuartoOrigen.sube
#print axioms CodexBAvocetasLaPreguntaPorUnCuartoOrigen.suficiente
#print axioms CodexBAvocetasLaPreguntaPorUnCuartoOrigen.necesaria
#print axioms CodexBAvocetasLaPreguntaPorUnCuartoOrigen.equivalencia
