import CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices

/- Codex B · R2111 · Avocetas. Si quedan fallos arbitrariamente
lejos, al refinar los tritos hay una continuación en la que
siguen quedando. El mismo argumento sirve para cualquier factor. -/
namespace CodexBAvocetasSiempreQuedaUnaContinuacionConFallos
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Huecos)
open Finset

variable {x J U V : ℕ}

theorem palomar {P : ℕ → Prop} {m : ℕ} (p : 0<m)
    (h : ∀b,∃q≥b,P q) :
    ∃a<m,∀b,∃q≥b,P (a+m*q) := by
  classical
  by_contra! r
  choose f g using r
  obtain ⟨i,t,z⟩ := exists_max_image (range m) (fun a=> if l : a<m then f a l else 0)
    (nonempty_range_iff.mpr p.ne')
  let B := if l : i<m then f i l else 0
  obtain ⟨q,w,v⟩ := h (B*m)
  have d := Nat.mod_lt q p
  have k : f (q%m) d≤B := by simpa [d,B] using z (q%m) (mem_range.mpr d)
  have a : B≤q/m := (Nat.le_div_iff_mul_le p).mpr w
  exact (g (q%m) d (q/m) (k.trans a)) (by rwa [Nat.mod_add_div])

theorem sigue (e : Huecos x J U) (l : U≤V) :
    ∃a<3^(V-U),Huecos (x+modulo J U*a) J V := by
  obtain ⟨a,b,s⟩ := palomar (by positivity : 0<3^(V-U)) e
  refine ⟨a,b,fun B=>?_⟩
  obtain ⟨q,w,v⟩ := s B
  have u : modulo J V=modulo J U*3^(V-U) := by
    rw [modulo,modulo,mul_assoc,←pow_add,Nat.add_sub_of_le l]
  refine ⟨q,w,?_⟩
  rw [u,add_assoc,mul_assoc (modulo J U),←mul_add]
  exact v

end CodexBAvocetasSiempreQuedaUnaContinuacionConFallos
#print axioms CodexBAvocetasSiempreQuedaUnaContinuacionConFallos.palomar
#print axioms CodexBAvocetasSiempreQuedaUnaContinuacionConFallos.sigue
