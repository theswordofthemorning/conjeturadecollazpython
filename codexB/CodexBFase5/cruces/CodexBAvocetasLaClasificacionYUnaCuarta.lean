import CodexBAvocetasLasTresFormasEnLaV

/- Codex B · R791 · Avocetas. Toda cuarta familia se ve en la fila con todos los relojes permitidos, a profundidad acotada en función de K y también tan arriba como se quiera. -/
namespace CodexBAvocetasLaClasificacionYUnaCuarta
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
open CodexBAvocetasLaPreguntaPorUnCuartoOrigen (Reconoce Completa necesaria suficiente)
open CodexBAvocetasNoSeOcultaAlAmpliar (Distinto nuevo vuelve)
open CodexBAvocetasLasTresFormasEnLaV (Formas)
open CodexBAvocetasFilaDeUves (N V positiva)
open CodexBAvocetasDeUnOrigenALaFila (instala_destino)
open CodexBAvocetasLaPruebaFinitaPorVentana (tabla correcto)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Empareja (d i : ℕ) := Dos (d+5) (N d i)
def Cuarta (d i : ℕ) := i<2^d ∧ Empareja d i ∧ ¬Formas d i

variable {w x d i K : ℕ}

theorem inicio (l : i<2^d) : V i%3≠0 ∧ 0<V i ∧ V i<ancho (d+1) 0 := by
  unfold V CodexBTodasLasClasesEnCadaLinea.linea ancho
  rw [pow_succ,pow_zero]
  omega

theorem equiv (l : i<2^d) : Empareja d i ↔ Destino (d+1) 0 (V i) := by
  obtain ⟨u,b,e⟩ := inicio l
  have z : N d i=fila (V i) (ancho (d+1) 0) := by
    funext p
    unfold N V CodexBAvocetasPreguntas.numero CodexBTodasLasClasesEnCadaLinea.linea fila ancho
    ring
  rw [Empareja,z,Destino,and_iff_right u,and_iff_right b,and_iff_right e]

theorem siempre (l : i<2^d) (f : Formas d i) : Empareja d i := by
  obtain ⟨u,b,e⟩ := inicio l
  exact (equiv l).mpr (suficiente u b e
    ((CodexBAvocetasLasTresFormasEnLaV.lectura ..).mpr f))

theorem tres (l : i<2^d) (g : tabla (d+1)=true) : Empareja d i ↔ Formas d i :=
  ⟨fun t=>(CodexBAvocetasLasTresFormasEnLaV.lectura ..).mp
    (necesaria ((correcto ..).mp g) le_rfl ((equiv l).mp t)),siempre l⟩

theorem cuarta (e : Origen K w x) (a : ¬Tres K w x) (H : ℕ) :
    ∃ d, H≤d ∧ d≤6*H+9*K+50 ∧ ∃ i, 0 < i ∧ Cuarta d i := by
  obtain ⟨j,l,r,i,p,t,z⟩ := instala_destino e.1 H
  obtain ⟨u,b,k⟩ := inicio t
  have h : Distinto K (0+peso (j+1) (V i)) (iterar (j+1) (V i)) := by
    rw [zero_add,z.1,z.2]
    exact nuevo e a
  rw [show j+K+1=K+(j+1) by omega] at k
  have g := vuelve u b k h
  rw [show K+(j+1)=j+K+1 by omega] at g
  exact ⟨j+K,by omega,r,i,p,t,(equiv t).mpr g.1,
    fun m=>g.2 ((CodexBAvocetasLasTresFormasEnLaV.lectura ..).mpr m)⟩

end CodexBAvocetasLaClasificacionYUnaCuarta
#print axioms CodexBAvocetasLaClasificacionYUnaCuarta.inicio
#print axioms CodexBAvocetasLaClasificacionYUnaCuarta.equiv
#print axioms CodexBAvocetasLaClasificacionYUnaCuarta.siempre
#print axioms CodexBAvocetasLaClasificacionYUnaCuarta.tres
#print axioms CodexBAvocetasLaClasificacionYUnaCuarta.cuarta
