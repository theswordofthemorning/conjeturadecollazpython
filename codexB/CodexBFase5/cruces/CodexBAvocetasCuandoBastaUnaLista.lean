import CodexBAvocetasTodasLasExcepcionesPorInsercion

/- Codex B · R763 · Avocetas. Una familia finita de semillas bajo inserciones existe exactamente cuando el bit está apagado. Un testigo de peso arbitrariamente alto impide cualquier lista así. -/
namespace CodexBAvocetasCuandoBastaUnaLista
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base miembro primero)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasInsertarPares
open CodexBAvocetasDelBitAlTramo (bit Plenas)
open CodexBAvocetasUnBloqueDecide (finito)
open CodexBAvocetasApareceUnTramoRecortable (limite)
open CodexBAvocetasLasOperacionesDelCatalogo (aplica todas)
open CodexBAvocetasLasFibrasDelCatalogo (indices dato)
open CodexBAvocetasConteoDeLasExcepciones (grado)
open CodexBAvocetasTodasLasExcepcionesPorInsercion (raiz)
open CodexBAvocetasMuchasEnCadaFecha (cercano)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasCuatroPorImpar (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def ListaFinita (g M p q : ℕ) := ∃ H, ∀ j i, i∈indices g M p q (j+1) →
  ∃ k<H, ∃ b∈indices g M p q (k+1), ∃ a, aplica a k b=(j,i)

variable {g M p q : ℕ}

theorem sin_limite (u : bit g M p q=true) (H : ℕ) :
    ∃ j i, i∈indices g M p q (j+1) ∧ H<peso j (base i) := by
  obtain ⟨w,v,_,y,e⟩ := cercano u H
  obtain ⟨i,_,a⟩ := positivo e.unidad (by omega : 0<w+1)
    (show 4*(w+1)+15≤(4*(w+1)+14)+1 by omega)
  have r := (primero ..).mpr a
  have z := (miembro ..).mp r
  exact ⟨_,i,dato e r,z.2.symm ▸ (show H<w+1 by omega)⟩

theorem imposible (u : bit g M p q=true) : ¬ListaFinita g M p q := by
  rintro ⟨H,h⟩
  obtain ⟨j,i,v,z⟩ := sin_limite u H
  obtain ⟨k,l,b,_,a,e⟩ := h j i v
  have t := (todas a k b (peso k (base b)) (iterar k (base b))).mpr ⟨rfl,rfl⟩
  rw [e] at t
  have p : peso j (base i)=peso k (base b) := t.2
  have f := pocos k (base b)
  omega

theorem finita (g M p q : ℕ) : ListaFinita g M p q ↔ bit g M p q=false := by
  constructor
  · intro h
    exact Bool.eq_false_iff.mpr fun t=>imposible t h
  intro t
  refine ⟨limite (grado g M p q),fun j i h=>?_⟩
  obtain ⟨k,b,e,a,_,r⟩ := raiz t h
  exact ⟨k,e.1,b,e.2,a,r⟩

theorem alternativa (g M p q : ℕ) : ListaFinita g M p q ↔ ¬Plenas g M p q := by
  rw [finita,←finito,Bool.eq_false_iff]

end CodexBAvocetasCuandoBastaUnaLista
#print axioms CodexBAvocetasCuandoBastaUnaLista.sin_limite
#print axioms CodexBAvocetasCuandoBastaUnaLista.imposible
#print axioms CodexBAvocetasCuandoBastaUnaLista.finita
#print axioms CodexBAvocetasCuandoBastaUnaLista.alternativa
