import CodexBCuatroEntradasDeCadaBloque

/- Codex B · R255. Las marcas anteriores a cada bloque
   sólo pueden ocupar los prefijos que la regla permite. -/
namespace CodexBSeparaLosGrupos
open Finset
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBUltimoTipoSuficiente (Filas)
open CodexBGruposDeCodigo (Regla Descifra cod grupo mem prefijo)
open CodexBCuatroEntradasDeCadaBloque (Capa recorta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b d w x y n k : ℕ} {e : Regla b} {F : ℕ → Prop} {z : Fin (4^b) → ℕ}
set_option maxHeartbeats 1650000

theorem restriccion (c : Capa w (b*n) b z) {i : Fin (4^b)}
    (t : k ∈ grupo F e a d (z i) (n+1)) :
    ∃ j : Fin (4^b), ∃ s∈grupo F e a d w n, k=j.val+4^b*s := by
  obtain ⟨y,q,H,g,rfl⟩ := mem.mp t
  rw [Nat.mul_succ] at g
  have v := recorta (b:=b) g
  rw [←Function.iterate_add_apply,add_comm b a,Function.iterate_add_apply] at v
  have r : Filas w (U^[a] (U^[b] y)) (b*n) :=
    ⟨fun l t=>((c.fondo i).1 l t).trans (v.1 l t),(c.fondo i).2.trans v.2⟩
  have t : ∀ j≤b*n, F (U^[j] (U^[b] y)) := by
    intro j l
    rw [←Function.iterate_add_apply]
    exact H _ (by rw [Nat.mul_succ];omega)
  exact ⟨e y,_,mem.mpr ⟨_,mantiene q _,t,r,rfl⟩,by rw [←add_assoc,cod]⟩

theorem separa (r : Descifra F e a d) (x y : ℕ) (s : ℕ)
    (t : k ∈ grupo F e a d x (s+1)) (u : k∈grupo F e a d y (s+1)) :
    ∀ i<b, lee (U^[i] x)=lee (U^[i] y) := by
  obtain ⟨v,p,H,h,g⟩ := mem.mp t
  obtain ⟨l,q,J,j,f⟩ := mem.mp u
  have c := congrArg (fun z=>z%(4^b)^d) (g.trans f.symm)
  change cod e v (d+(s+1))%(4^b)^d=cod e l (d+(s+1))%(4^b)^d at c
  rw [prefijo,prefijo] at c
  intro i z
  have b' : i<b*(s+1) := z.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  exact (h.1 _ b').trans ((r p q (H 0 (by omega)) (J 0 (by omega)) c _ z).trans (j.1 _ b').symm)

theorem disjuntos (r : Descifra F e a d) (v : Capa w (b*n) b z) :
    (↑(univ : Finset (Fin (4^b))) : Set (Fin (4^b))).PairwiseDisjoint
      (fun i=>grupo F e a d (z i) (n+1)) := by
  intro i _ j _ t
  apply disjoint_left.mpr
  intro k h g
  exact t (v.separa i j (separa r _ _ n h g))

end CodexBSeparaLosGrupos
#print axioms CodexBSeparaLosGrupos.restriccion
#print axioms CodexBSeparaLosGrupos.separa
#print axioms CodexBSeparaLosGrupos.disjuntos

