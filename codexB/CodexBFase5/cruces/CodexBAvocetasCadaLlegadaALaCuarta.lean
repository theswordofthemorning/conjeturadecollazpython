import CodexBAvocetasNueveOrigenesAdicionales

/- Codex B · R809 · Avocetas. Cada llegada a X con una de las nueve firmas da una columna fuera de las tres familias. Tres ejemplos dan dos fechas cada uno. -/
namespace CodexBAvocetasCadaLlegadaALaCuarta
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasLosTresOrigenes (Origen Tres)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta)
open CodexBAvocetasLaCuartaEnSetenta (X)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBTrazo (Trazo)
open CodexBAvocetasNueveOrigenesAdicionales (Nueve disponible adicional)
open CodexBAvocetasCuentaDeUnaFibra (grupo cuenta primero)
open CodexBAvocetasVentanaSobreLaFila (rango posicion)
open CodexBAvocetasNoSeOcultaAlAmpliar (Distinto nuevo vuelve)
open CodexBAvocetasLaClasificacionYUnaCuarta (inicio equiv)

variable {j w K i : ℕ}

theorem cuarta (h : Nueve K w) (a : Trazo (j+1) w (V i) X) : Cuarta (j+K) i := by
  have e := disponible h
  have t : i<2^(j+K) := by
    rw [rango,←(posicion j i).1,←(posicion j i).2,a.1,a.2]
    exact e.1.2.2.1
  obtain ⟨u,b,k⟩ := inicio t
  have v : Distinto K (0+peso (j+1) (V i)) (iterar (j+1) (V i)) := by
    rw [zero_add,a.1,a.2]
    exact nuevo e (adicional h)
  rw [show j+K+1=K+(j+1) by omega] at k
  have s := vuelve u b k v
  rw [show K+(j+1)=j+K+1 by omega] at s
  exact ⟨t,(equiv t).mpr s.1,fun f=>s.2 ((CodexBAvocetasLasTresFormasEnLaV.lectura ..).mpr f)⟩

theorem ambas (l : w≤3) (a : Trazo (j+1) w (V i) X) :
    Cuarta (j+(71-2*w)) i ∧ Cuarta (j+(74-2*w)) i := by
  exact ⟨cuarta (Or.inl ⟨l,by omega⟩) a,cuarta (Or.inr ⟨by omega,by omega⟩) a⟩

theorem seis :
    (Cuarta 72 35303692060 ∧ Cuarta 75 35303692060) ∧
    (Cuarta 73 125524238436 ∧ Cuarta 76 125524238436) ∧
    (Cuarta 74 251048476873 ∧ Cuarta 77 251048476873) := by
  refine ⟨ambas (j:=1) (w:=0) (by decide) ?_,ambas (j:=6) (w:=2) (by decide) ?_,
    ambas (j:=7) (w:=2) (by decide) ?_⟩
  all_goals unfold Trazo;decide +kernel

end CodexBAvocetasCadaLlegadaALaCuarta
#print axioms CodexBAvocetasCadaLlegadaALaCuarta.cuarta
#print axioms CodexBAvocetasCadaLlegadaALaCuarta.ambas
#print axioms CodexBAvocetasCadaLlegadaALaCuarta.seis
