import CodexBAvocetasDeUnOrigenALaFila

/- Codex B · R789 · Avocetas. Si el primer origen disponible es nuevo, abrir la ventana aún más no lo convierte en uno de los tres. La afirmación vale en ambos bordes del rango. -/
namespace CodexBAvocetasNoSeOcultaAlAmpliar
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
open CodexBAvocetasLaPreguntaPorUnCuartoOrigen (Reconoce suficiente sube)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Distinto (K w x : ℕ) := Destino K w x ∧ ¬Reconoce K w x

variable {K w x j : ℕ}

theorem nuevo (e : Origen K w x) (t : ¬Tres K w x) : Distinto K w x := by
  refine ⟨e.1,?_⟩
  cases K with
  | zero => exact t
  | succ K =>
    rw [Reconoce]
    obtain ⟨u,b,d,_⟩ := e.1
    obtain ⟨a,c⟩ := siguiente b d
    exact fun h=>(e.2.resolve_left (by omega))
      (suficiente (unidad u) a c (h.resolve_left t))

theorem anterior (u : x%3≠0) (b : 0<x) (d : x<ancho (K+1) w)
    (l : Distinto K (w+x%2) (T x)) : Distinto (K+1) w x := by
  refine ⟨sube u b d l.1,?_⟩
  rw [Reconoce]
  rintro (t|t)
  · exact ((tres t).2.resolve_left (by omega)) l.1
  exact l.2 t

theorem vuelve (u : x%3≠0) (b : 0<x) (d : x<ancho (K+j) w)
    (l : Distinto K (w+peso j x) (iterar j x)) : Distinto (K+j) w x := by
  induction j generalizing x w with
  | zero => simpa only [peso,iterar,add_zero] using l
  | succ j ih =>
    rw [←add_assoc] at d ⊢
    rw [peso,iterar,←add_assoc] at l
    obtain ⟨a,c⟩ := siguiente b d
    exact anterior u b d (ih (unidad u) a c l)

end CodexBAvocetasNoSeOcultaAlAmpliar
#print axioms CodexBAvocetasNoSeOcultaAlAmpliar.nuevo
#print axioms CodexBAvocetasNoSeOcultaAlAmpliar.anterior
#print axioms CodexBAvocetasNoSeOcultaAlAmpliar.vuelve
