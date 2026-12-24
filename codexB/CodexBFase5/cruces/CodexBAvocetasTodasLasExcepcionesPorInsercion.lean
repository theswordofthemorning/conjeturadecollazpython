import CodexBAvocetasTodoVieneDeUnaSemilla

/- Codex B · R762 · Avocetas. Para la rama de peso acotado, las semillas tienen fechas positivas a lo sumo 3 por 3^(W+1) menos 3. Se obtienen todos los índices y sólo ellos. -/
namespace CodexBAvocetasTodasLasExcepcionesPorInsercion
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base miembro primero)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasInsertarPares
open CodexBAvocetasDelBitAlTramo (Acierto bit equiv)
open CodexBAvocetasApareceUnTramoRecortable (limite)
open CodexBAvocetasLasOperacionesDelCatalogo (aplica todas)
open CodexBAvocetasTodoVieneDeUnaSemilla (genera)
open CodexBAvocetasLasFibrasDelCatalogo (indices lista dato)
open CodexBAvocetasCatalogoDeDestinos (criterio)
open CodexBAvocetasConteoDeLasExcepciones (grado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Semilla (g M p q k b : ℕ) :=
  k<limite (grado g M p q) ∧ b∈indices g M p q (k+1)

variable {g M p q j i k b : ℕ}

theorem propaga (u : b∈indices g M p q (k+1)) {a : List ℕ} (m : aplica a k b=(j,i)) :
    i∈indices g M p q (j+1) := by
  have e := (equiv ..).mp (mem_filter.mp u).2
  have z := (todas a k b (peso (k+1) (V b)) (iterar (k+1) (V b))).mpr
    ((miembro ..).mp ((primero ..).mpr ⟨rfl,rfl⟩))
  rw [m] at z
  exact dato e ((miembro ..).mpr z)

theorem raiz (t : bit g M p q=false) (h : i∈indices g M p q (j+1)) :
    ∃ k b, Semilla g M p q k b ∧ ∃ a : List ℕ, a.length≤j ∧ aplica a k b=(j,i) := by
  have x := (mem_filter.mp h).2
  have u := (equiv ..).mp x
  have l : (peso (j+1) (V i),iterar (j+1) (V i))∈lista g M p q :=
    List.mem_toFinset.mpr ((criterio t ..).mp x)
  have z : Trazo j (peso (j+1) (V i)) (base i) (iterar (j+1) (V i)) :=
    (miembro ..).mp ((primero ..).mpr ⟨rfl,rfl⟩)
  obtain ⟨k,f,b,d,a,r,v⟩ := genera z (le_sup (f:=Prod.fst) l)
  exact ⟨k,b,⟨f,dato u ((miembro ..).mpr d)⟩,a,r,v⟩

theorem exacto (t : bit g M p q=false) (j i : ℕ) :
    i∈indices g M p q (j+1) ↔
    ∃ k b, Semilla g M p q k b ∧ ∃ a, aplica a k b=(j,i) := by
  constructor
  · intro h
    obtain ⟨k,b,e,a,_,r⟩ := raiz t h
    exact ⟨k,b,e,a,r⟩
  rintro ⟨k,b,e,a,r⟩
  exact propaga e.2 r

end CodexBAvocetasTodasLasExcepcionesPorInsercion
#print axioms CodexBAvocetasTodasLasExcepcionesPorInsercion.propaga
#print axioms CodexBAvocetasTodasLasExcepcionesPorInsercion.raiz
#print axioms CodexBAvocetasTodasLasExcepcionesPorInsercion.exacto
