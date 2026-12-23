import CodexBSeparaLosGrupos

/- Codex B · R256. Con 4^b marcas no puede perderse
   ninguna combinación al prolongar por la izquierda un
   grupo de tamaño mínimo. Los grupos que resultan
   vuelven a tener ese mismo tamaño. -/
namespace CodexBIgualdadEnElGrupoMenor
open Finset
open CodexBTodasLasUniones (Sitio)
open CodexBGruposDeCodigo (Regla Descifra grupo Menor)
open CodexBCuatroEntradasDeCadaBloque (Capa)
open CodexBSeparaLosGrupos (restriccion disjuntos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b d m w n : ℕ} {e : Regla b} {F : ℕ → Prop} {z : Fin (4^b) → ℕ}
set_option maxHeartbeats 550000

def anade (p : ℕ × Fin (4^b)) := p.2.val+4^b*p.1
def todas (b : ℕ) (s : Finset ℕ) := (s ×ˢ (univ : Finset (Fin (4^b)))).image anade

theorem inyectiva : Function.Injective (anade (b:=b)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ a
  change i.val+4^b*x=j.val+4^b*y at a
  have f := congrArg (fun z=>z%(4^b)) a
  change (i.val+4^b*x)%(4^b)=(j.val+4^b*y)%(4^b) at f
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at f
  rw [f] at a
  have t : x=y := Nat.mul_left_cancel (show 0<(4:ℕ)^b by positivity) (Nat.add_left_cancel a)
  exact Prod.ext t (Fin.ext f)

theorem cuenta (s : Finset ℕ) : (todas b s).card=s.card*4^b := by
  rw [todas,card_image_of_injective _ inyectiva,card_product,card_univ,Fintype.card_fin]

theorem dentro (e : Regla b) (a d : ℕ) (v : Capa w (b*n) b z) :
    (univ.biUnion fun i=>grupo F e a d (z i) (n+1)) ⊆ todas b (grupo F e a d w n) := by
  intro k t
  obtain ⟨i,_,a⟩ := mem_biUnion.mp t
  obtain ⟨j,s,h,rfl⟩ := restriccion v a
  exact mem_image.mpr ⟨(s,j),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem igualdad (r : Descifra F e a d) (u : Menor F e a d m) (g0 : (grupo F e a d w n).card=m)
    (v : Capa w (b*n) b z) :
    (univ.biUnion fun i=>grupo F e a d (z i) (n+1))=todas b (grupo F e a d w n) ∧
      ∀ i, (grupo F e a d (z i) (n+1)).card=m := by
  have h (i : Fin (4^b)) (_ : i∈(univ : Finset (Fin (4^b)))) :
      m≤(grupo F e a d (z i) (n+1)).card := u (v.sitios i) _
  have q := sum_le_sum h
  have t := card_le_card (dentro (F:=F) e a d v)
  have s := disjuntos r v
  have el : (∑ _i : Fin (4^b), m)= (todas b (grupo F e a d w n)).card := by
    rw [cuenta,g0,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  rw [card_biUnion s] at t
  have j := le_antisymm q (t.trans_eq el.symm)
  refine ⟨eq_of_subset_of_card_le (dentro (F:=F) e a d v) ?_,?_⟩
  · rw [card_biUnion s,←el,j]
  intro i
  exact ((sum_eq_sum_iff_of_le h).mp j i (mem_univ _)).symm

def suma (b : ℕ) (g : ℕ → ℤ) (s : ℕ) : ℤ := ∑ i : Fin (4^b), g (i.val+4^b*s)

theorem traslada (r : Descifra F e a d) (u : Menor F e a d m) (g0 : (grupo F e a d w n).card=m)
    (v : Capa w (b*n) b z) (g : ℕ → ℤ) :
    ∑ s ∈ grupo F e a d w n, suma b g s =
      ∑ i, ∑ t ∈ grupo F e a d (z i) (n+1), g t := by
  rw [←sum_biUnion (disjuntos r v),(igualdad r u g0 v).1,todas,
    sum_image inyectiva.injOn,sum_product]
  rfl

end CodexBIgualdadEnElGrupoMenor
#print axioms CodexBIgualdadEnElGrupoMenor.inyectiva
#print axioms CodexBIgualdadEnElGrupoMenor.cuenta
#print axioms CodexBIgualdadEnElGrupoMenor.dentro
#print axioms CodexBIgualdadEnElGrupoMenor.igualdad
#print axioms CodexBIgualdadEnElGrupoMenor.traslada

