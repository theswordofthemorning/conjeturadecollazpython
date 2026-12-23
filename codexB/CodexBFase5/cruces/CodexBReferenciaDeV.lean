import CodexBLimiteDeGrupos
import CodexBListaDeV
import CodexBSaldoRelativo

/- Codex B · El test por referencia aplicado a vértices clásicos
   identifica una V, dos representantes y todos los destinos comunes. -/
namespace CodexBReferenciaDeV
open Hienas Function IgualdadIdentitaria CodexBVertice CodexBUnionDeV
open CodexBPruebaPorReferencia CodexBSaldoRelativo
open CodexBDosRepresentantes (Pareja Resume Llega Comun)
variable {x y a b D d j : ℕ} {S : ℕ → Prop}

theorem va (x y : ℕ) : Va x y ↔ Llega C x y := by
  simp only [Va,Llega,avance]

theorem test (a b D : ℕ) : Toca C a b D D ↔
    ∃ i≤D, ∃ j≤D, camino i a=camino j b := by
  simp only [Toca,avance]

theorem encuentro (g : Toca C a b D D) : Identicos a b := by
  obtain ⟨i,_,j,_,s⟩ := (test _ _ _).mp g
  exact ⟨i,j,s⟩

theorem vertice (ha : EsV a) (hb : EsV b)
    (t : C^[d] a=C^[j] b) (l : j≤D)
    (p : ∀ i<d, ∀ k≤D, C^[i] a≠C^[k] b) : EsV (C^[d] a) := by
  cases d with
  | zero => exact ha
  | succ d =>
    cases j with
    | zero => rw [t];exact hb
    | succ j =>
      rw [iterate_succ_apply',iterate_succ_apply'] at t
      rw [iterate_succ_apply']
      exact bifurca (p d (by omega) j (by omega)) t

theorem grupo (h : ∀ x, S x → EsV x) (p : S a) (g : Cubre C S a D D) :
    ∃ d≤D, EsV (camino d a) ∧ (∀ x, S x → ∃ k≤D+d, camino k x=camino d a) ∧
      (∀ t, Va (camino d a) t ↔ ∀ x, S x → Va x t) ∧
      ∃ b, S b ∧ Junta a b (camino d a) ∧
        (∀ t, (∀ x, S x → Va x t) ↔ Va a t ∧ Va b t) ∧
        ∃ j≤D, camino d a=camino j b ∧ ∀ i<d, ∀ k≤D, camino i a≠camino k b := by
  obtain ⟨i,l,w,q,b,r,f,z,j,u,t,m⟩ := certificado p g
  have e := vertice (h _ p) (h _ r) t u m
  simp only [avance]
  refine ⟨i,l,e,w,?_,b,r,⟨e,?_⟩,?_,j,u,t,m⟩
  · intro t
    simp only [va]
    exact q t
  · intro t
    simp only [va]
    exact z t
  intro t
  simp only [va]
  exact f t

theorem dos (h : ∀ x, S x → EsV x) (p : S a) (g : ∃ t, ∀ x, S x → Va x t) :
    ∃ b, S b ∧ ∃ v, Junta a b v ∧ (∀ t, Va v t ↔ ∀ x, S x → Va x t) := by
  have e : ∃ t, Comun C S t := by simpa only [va,Comun] using g
  obtain ⟨d,r,_,b,u,f,_,_⟩ := CodexBDosRepresentantes.reduce p e
  have z : Identicos a b := by
    have k := (r _).mp (CodexBDosRepresentantes.aqui _ _)
    exact identicos_trans (identidad ((va _ _).mpr (k _ p)))
      (identicos_symm (identidad ((va _ _).mpr (k _ u))))
  obtain ⟨v,s⟩ := CodexBUnionDeV.existe (h _ p) (h _ u) z
  refine ⟨b,u,v,s,fun t=>?_⟩
  rw [s.2]
  simp only [va]
  exact (f t).symm

end CodexBReferenciaDeV
#print axioms CodexBReferenciaDeV.test
#print axioms CodexBReferenciaDeV.vertice
#print axioms CodexBReferenciaDeV.grupo
#print axioms CodexBReferenciaDeV.dos
