import CodexBAvocetasLaPrimeraFechaDeUnCodigo

/- Codex B · R1046 · Avocetas. Una llegada sin normalizar se conserva al anteponer ceros. Su primera columna se obtiene sin exigir ningún comienzo especial. -/
namespace CodexBAvocetasLaAlturaDeUnSoloRepresentante
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes propaga minimo techo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasLaPrimeraRacha (positiva cotas)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira multiplica)
open CodexBAvocetasLaTablaDeLasAusencias (coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaPrimeraFechaDeUnCodigo (codigo Presente Entra cancela lee avanza primera unica tarde)

def Origen (w y m : ℕ) := ∀ d, (∃ i, Firma d i w y) ↔ m≤d

theorem desde (f : Firma d i w y) : ∃ m≤d, Origen w y m := by
  classical
  have h : ∃ a, ∃ j, Firma a j w y := ⟨d,i,f⟩
  refine ⟨Nat.find h,Nat.find_min' h ⟨i,f⟩,fun k=>⟨fun t=>Nat.find_min' h t,?_⟩⟩
  intro l
  obtain ⟨j,g⟩ := Nat.find_spec h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_,eleva g a⟩

theorem final (s : Semillas L W H) (v : y<3^W) (q : y%3≠0) :
    ∃ m≤H, Origen W y m := by
  obtain ⟨i,_,f⟩ := s y q v
  exact desde (f 0 (by omega))

theorem en_paso (f : Firma d i w y) (p : Paso w y 0 z) :
    codigo (d+1) w z=codigo d w y ∧ ∃ j, Firma (d+1) j w z := by
  obtain ⟨j,_,g⟩ := sube f p
  refine ⟨?_,_,g⟩
  unfold codigo
  rw [pow_succ,mul_assoc]
  exact (multiplica p).mul_left (2^d)

theorem alarga_fecha (f : Firma d i w y) (a : d≤e) :
    ∃ j x, Firma e j w x ∧ codigo e w x=codigo d w y := by
  induction e, a using Nat.le_induction with
  | base => exact ⟨i,y,f,rfl⟩
  | succ e _ ih =>
    obtain ⟨j,x,g,b⟩ := ih
    obtain ⟨z,p⟩ := elige w x (by decide : 0≤1)
    obtain ⟨t,k,h⟩ := en_paso g p
    exact ⟨k,z,h,t.trans b⟩

end CodexBAvocetasLaAlturaDeUnSoloRepresentante
#print axioms CodexBAvocetasLaAlturaDeUnSoloRepresentante.desde
#print axioms CodexBAvocetasLaAlturaDeUnSoloRepresentante.final
#print axioms CodexBAvocetasLaAlturaDeUnSoloRepresentante.en_paso
#print axioms CodexBAvocetasLaAlturaDeUnSoloRepresentante.alarga_fecha
