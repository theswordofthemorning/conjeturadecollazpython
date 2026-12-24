import CodexBAvocetasDieciseisEnElPaso

/- Codex B · R824 · Avocetas. En caso de coincidencia de pendientes, el segundo encuentro usa las fechas cuarta y tercera. Sólo queda una de dos entradas según la paridad del exponente. -/
namespace CodexBAvocetasDosPosibilidadesLocales
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasEstadoComunAcotado (acota)
open CodexBAvocetasDieciseisEnElPaso (quita vuelta)

def Opciones (y e r s m : ℕ) :=
  m=1 ∧ r=2 ∧ ((e%2=0 ∧ y=1 ∧ s=3) ∨ (e%2=1 ∧ y=2 ∧ s=1))

local instance (y v r s m : ℕ) : Decidable (Local y v r s m) := by unfold Local;infer_instance
local instance (y e r s m : ℕ) : Decidable (Opciones y e r s m) := by unfold Opciones;infer_instance

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem tabla : ∀ e<4, ∀ y<131, ∀ m<2, ∀ r<4, ∀ s<4,
    0<y → 0<r → 0<s → r≠s → (Local y (3^e%16) r s m ↔ Opciones y e r s m) := by
  decide +kernel

theorem clasifica (u : 0<y) (l : m≤1) (a : 0<r) (b : r≤3)
    (c : 0<s) (d : s≤3) (g : r≠s) (e : ℕ) :
    Local y (3^e) r s m ↔ Opciones y e r s m := by
  by_cases z : y≤130
  · have h := tabla (e%4) (by omega) y (by omega) m (by omega) r (by omega) s (by omega) u a c g
    rw [quita l,vuelta,h,Opciones,Opciones,show e%4%2=e%2 by omega]
  exact iff_of_false (fun f=>z (acota l g f)) (by unfold Opciones;omega)

theorem segunda (h : Caso K w x p q r s t) (g : Igual K w x r s t) :
    Opciones (iterar K x) (w+peso K x+2) r s (K+4-t) := by
  obtain ⟨_,_,_,b,d,_,_,_,_,_,z⟩ := datos h.orden
  obtain ⟨a,c,l⟩ := desfase h.orden g
  exact (clasifica (positivo h.origen.1.2.1 _) l a b c d z _).mp (reduce h g)

end CodexBAvocetasDosPosibilidadesLocales
#print axioms CodexBAvocetasDosPosibilidadesLocales.tabla
#print axioms CodexBAvocetasDosPosibilidadesLocales.clasifica
#print axioms CodexBAvocetasDosPosibilidadesLocales.segunda
