import CodexBAvocetasDeLasListasALosDosExtremos

/- Codex B · R868 · Avocetas. Cada orden solicita una sola columna en uno de tres niveles. El número de impares de los k primeros pasos determina el nivel que se usa. -/
namespace CodexBAvocetasLevantarUnaColumnaMixta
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

def cuatro (f : Fila) (D z : ℕ) := lee f (fila z D)

def Tres (w : ℕ) (f : Fila) :=
  ∀ W, w≤W → W≤w+2 → ∀ y, y%3≠0 → y<3^W → cuatro f (3^W) y=false

def posiciones (f : Fila) (D z : ℕ) : Fila := fun i=>f (D*i+z)

theorem tablero (f : Fila) (D z : ℕ) :
    cuatro f D z=CodexBAvocetasEliminacion.lee 3 (fun _=>f) D z := by
  simp only [cuatro,fila,lee,Bool.xor_false,CodexBAvocetasEliminacion.lee,
    CodexBAvocetasEliminacion.sigue]
  ring_nf

theorem lleva (u : Respeta f) (e : Trazo d i x y) (m : ℕ) :
    cuatro f (2^d*m) x=cuatro f (3^i*m) y := by
  rw [tablero,tablero]
  exact columnas (F:=fun _=>f) (fun _=>u) e 3 m

theorem proyecta (u : Respeta f) (h : Tres w f) (l : v+peso k x≤2)
    (p : x%3≠0) (c : x<2^k*3^(v+w)) :
    cuatro f (2^k*3^(v+w)) x=false := by
  have b := interior (x:=x) (y:=2^k*3^(v+w)-x) (b:=3^(v+w)) (d:=k)
    (Nat.add_sub_of_le c.le) (by omega)
  rw [←pow_add] at b
  rw [lleva u (show Trazo k (peso k x) x (iterar k x) from ⟨rfl,rfl⟩),←pow_add]
  exact h _ (by omega) (by omega) _ (sigue p k) b

theorem cambio (f : Fila) (D z i s : ℕ) :
    lee (posiciones f D z) (fila i s)=cuatro f (s*D) (D*i+z) := by
  simp only [posiciones,cuatro,fila,lee]
  ring_nf

theorem mezcla (u : Respeta f) (h : Tres w f) (b : 0<w) (p : z%3≠0) (c : z<3^w) :
    Anula (3^w) z (posiciones f (3^w) z) := by
  rintro ⟨k,v,i⟩ ⟨_,l,g⟩
  change i<2^k*3^v at l
  have a : (3^w*i+z)%3≠0 := by
    have : 3∣3^w*i := dvd_mul_of_dvd_left (dvd_pow_self _ b.ne') _
    omega
  have t : 3^w*i+z<2^k*3^(v+w) := by
    apply lt_of_lt_of_le (show 3^w*i+z<3^w*(i+1) by rw [Nat.mul_succ];omega)
    exact (Nat.mul_le_mul_left _ l).trans_eq (by ring)
  rw [cambio,salto]
  dsimp only
  rw [mul_assoc,←pow_add]
  exact proyecta u h g a t

end CodexBAvocetasLevantarUnaColumnaMixta
#print axioms CodexBAvocetasLevantarUnaColumnaMixta.tablero
#print axioms CodexBAvocetasLevantarUnaColumnaMixta.lleva
#print axioms CodexBAvocetasLevantarUnaColumnaMixta.proyecta
#print axioms CodexBAvocetasLevantarUnaColumnaMixta.cambio
#print axioms CodexBAvocetasLevantarUnaColumnaMixta.mezcla
