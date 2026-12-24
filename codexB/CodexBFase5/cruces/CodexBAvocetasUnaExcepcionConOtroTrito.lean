import CodexBAvocetasLaParejaDeLasDosRamasAltas

/- Codex B · R873 · Avocetas. El supuesto fallo se mueve dentro de la misma ventana. La nueva excepción cumple 4x' = 3x+1 o 4x' = 3x+1+2D y conserva la respuesta. -/
namespace CodexBAvocetasUnaExcepcionConOtroTrito
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasDecidirLaListaPorCuatroBits (elige)

open CodexBAvocetasDeLasListasALosDosExtremos (Anula extremos_de_cuatro)
open CodexBAvocetasColumnas (Respeta Invariantes columnas)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)

open CodexBAvocetasLevantarUnaColumnaMixta (cuatro Tres posiciones mezcla)
open CodexBAvocetasReducirTodoElPeriodo (doble)

open CodexBAvocetasDeTresNivelesAUnSalto (Salto recupera)
open CodexBAvocetasCuatroPorImpar (unidad)

open CodexBAvocetasElGiroRecuperaCadaUnidad (todas)

open CodexBAvocetasHastaElDobleDelNivel (Piso Fase menor par mitad doble_piso despliega)
variable {r n : ℕ}

open CodexBAvocetasLaParejaDeLasDosRamasAltas (pareja cuatro_pisos)

def Excepcion (D : ℕ) (f : Fila) (x : ℕ) := x%3≠0 ∧ x<2*D ∧ f x≠f 1

def Inicial (D : ℕ) (f : Fila) := ∀ x, x%3≠0 → 3*x<4*D → f x=f 1

theorem inicia (l : Inicial D f) : Piso D f :=
  fun i p b=>l i p (by omega)

theorem arriba (u : Respeta f) (l : Inicial D f) (b : Excepcion D f x) :
    x%2=1 ∧ 4*D≤3*x := by
  obtain ⟨p,v,h⟩ := b
  have a : x%2≠0 := fun e=>h (mitad u (inicia l) p e v)
  have c : ¬3*x<4*D := fun r=>h (l _ p r)
  omega

theorem impar (u : Respeta f) (e : x%2=1) : f x=f ((3*x+1)/2) := by
  apply u
  exact (CodexBIdentidad.shortcut ..).mpr ⟨1,0,by rw [iterar,iterar,iterar,T];split <;> omega⟩

theorem sube (u : Respeta f) (h : Fase D f) (l : Inicial D f)
    (e : 3∣D) (o : D%2=1) (b : Excepcion D f x) :
    ∃ y, Excepcion D f y ∧ (4*y=3*x+1 ∨ 4*y=3*x+1+2*D) := by
  obtain ⟨p,c⟩ := arriba u l b
  obtain ⟨_,t,a⟩ := b
  let r := (3*x+1)/2
  have g : f x=f r := impar u p
  have v : 2*r=3*x+1 := by unfold r;omega
  by_cases s : r%2=0
  · have z := g.trans (par u s)
    exact ⟨r/2,⟨by omega,by omega,fun k=>a (z.trans k)⟩,Or.inl (by omega)⟩
  have z := g.trans (pareja u h (inicia l) e o (x:=r) (by omega) (by omega)
    (by omega) (by omega))
  exact ⟨(r+D)/2,⟨by omega,by omega,fun k=>a (z.trans k)⟩,Or.inr (by omega)⟩

end CodexBAvocetasUnaExcepcionConOtroTrito
#print axioms CodexBAvocetasUnaExcepcionConOtroTrito.inicia
#print axioms CodexBAvocetasUnaExcepcionConOtroTrito.arriba
#print axioms CodexBAvocetasUnaExcepcionConOtroTrito.impar
#print axioms CodexBAvocetasUnaExcepcionConOtroTrito.sube
