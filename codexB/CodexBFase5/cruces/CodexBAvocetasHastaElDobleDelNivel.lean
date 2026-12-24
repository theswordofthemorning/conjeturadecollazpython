import CodexBAvocetasElGiroRecuperaCadaUnidad

/- Codex B · R871 · Avocetas. En la primera potencia D, los tres niveles de paridad recuperan la marca de todas las unidades menores que 2D. -/
namespace CodexBAvocetasHastaElDobleDelNivel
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

def Piso (D : ℕ) (f : Fila) := ∀ x, x%3≠0 → x<D → f x=f 1

def Fase (D : ℕ) (f : Fila) := ∀ z, z%3≠0 → z<D → cuatro f D z=false

theorem menor (h : Piso D f) (c : d≤D) : Piso d f :=
  fun i u l=>h i u (l.trans_le c)

theorem par (u : Respeta f) (e : x%2=0) : f x=f (x/2) := by
  have a : 2^1*(x/2)=x := by norm_num;omega
  exact (congrArg f a).symm.trans (doble u 1 _)

theorem mitad (u : Respeta f) (h : Piso D f) (p : x%3≠0) (e : x%2=0) (b : x<2*D) :
    f x=f 1 := (par u e).trans (h _ (by omega) (by omega))

theorem doble_piso (u : Respeta f) (h : Tres w f) (b : 0<w) : Piso (2*3^w) f := by
  have r := recupera u h b
  have g : Piso (3^w) f := fun _ p t=>todas u r b p t
  intro x p c
  by_cases z : x<3^w
  · exact g x p z
  have e : 3∣3^w := dvd_pow_self _ b.ne'
  have v : (x-3^w)%3≠0 := by omega
  have a : x-3^w<3^w := by omega
  have q := r _ v a
  rw [Nat.add_sub_of_le (by omega : 3^w≤x)] at q
  exact q.symm.trans (g _ v a)

theorem despliega (h : Fase D f) (p : z%3≠0) (l : z<D) :
    (f z ^^ f (D+z) ^^ f (2*D+z) ^^ f (3*D+z))=false := by
  simpa only [cuatro,fila,lee,Bool.xor_false,Bool.xor_assoc] using h z p l

end CodexBAvocetasHastaElDobleDelNivel
#print axioms CodexBAvocetasHastaElDobleDelNivel.menor
#print axioms CodexBAvocetasHastaElDobleDelNivel.par
#print axioms CodexBAvocetasHastaElDobleDelNivel.mitad
#print axioms CodexBAvocetasHastaElDobleDelNivel.doble_piso
#print axioms CodexBAvocetasHastaElDobleDelNivel.despliega
