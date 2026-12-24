import CodexBAvocetasUnSoloNivelEnCadaOrden

/- Codex B · R891 · Avocetas. Al quitar el factor ocho aparece una traslación de longitud D hasta 3D. En la clase 3 módulo 4 se obtiene otra hasta 320D. -/
namespace CodexBAvocetasLasDosTraslaciones
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasCuatroListasParaTresNiveles (Orden salto fila claves)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
open CodexBAvocetasDecidirLaListaPorCuatroBits (resto)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro posiciones cambio lleva)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor par)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {D d z y i s k v w x r : ℕ} {f g : Fila} {t : Orden} {l : List Orden}

open CodexBAvocetasLasDosFamiliasDeNueveBits (Legal Pide Incidencia traduce)

open CodexBAvocetasUnSoloNivelEnCadaOrden (Bien localiza igual)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasDeTresNivelesAUnSalto (Salto)
open CodexBAvocetasElGiroRecuperaCadaUnidad (todas)

theorem resto_unidad (p : x%3≠0) (e : 3∣D) : x%D%3≠0 := by
  rwa [Nat.mod_mod_of_dvd x e]

theorem desde (C : Incidencia) (u : Respeta f) (h : Bien w (x%3^w) f) (b : 0<w)
    (p : x%3≠0) (a : (s=8 ∧ x<24*3^w ∧ x%8=0) ∨ (s=4 ∧ x<320*3^w ∧ x%4=3)) :
    f x=f (s*3^w+x) := by
  have e : 3∣3^w := dvd_pow_self _ b.ne'
  have t : 0<3^w := by positivity
  have l := Nat.div_add_mod x (3^w)
  have r : Pide (3^w) (x%3^w) (x/3^w) s := by
    unfold Pide
    rw [l,Nat.div_lt_iff_lt_mul t,Nat.div_lt_iff_lt_mul t]
    exact a
  have g := igual C u h b (resto_unidad p e) (Nat.mod_lt _ t) r
  rwa [l] at g

theorem baja (C : Incidencia) (u : Respeta f) (h : Bien w (8*x%3^w) f) (b : 0<w)
    (p : x%3≠0) (c : x<3*3^w) : f x=f (3^w+x) := by
  have a := desde (s:=8) C u h b (by omega : (8*x)%3≠0)
    (.inl ⟨rfl,by omega,by omega⟩)
  rw [←doble u 3 x,←doble u 3 (3^w+x),mul_add]
  exact a

def Corto (D : ℕ) (f : Fila) := ∀ x, x%3≠0 → x<3*D → f x=f (D+x)
def Largo (D : ℕ) (f : Fila) := ∀ x, x%3≠0 → x<320*D → x%4=3 → f x=f (4*D+x)

theorem ambos (C : Incidencia) (u : Respeta f) (h : Fase (3^(w+5)) f) (b : 0<w) :
    Corto (3^w) f ∧ Largo (3^w) f := by
  have e : 3∣3^w := dvd_pow_self _ b.ne'
  have t : 0<3^w := by positivity
  constructor
  · intro x p c
    exact baja C u (localiza u h b (resto_unidad (by omega : 8*x%3≠0) e)
      (Nat.mod_lt _ t)) b p c
  intro x p c r
  exact desde C u (localiza u h b (resto_unidad p e) (Nat.mod_lt _ t)) b p
    (.inr ⟨rfl,c,r⟩)

end CodexBAvocetasLasDosTraslaciones
#print axioms CodexBAvocetasLasDosTraslaciones.resto_unidad
#print axioms CodexBAvocetasLasDosTraslaciones.desde
#print axioms CodexBAvocetasLasDosTraslaciones.baja
#print axioms CodexBAvocetasLasDosTraslaciones.ambos
