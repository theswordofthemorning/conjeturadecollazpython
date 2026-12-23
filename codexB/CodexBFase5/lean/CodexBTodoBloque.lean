import CodexBTrasladaBloque
import CodexBUveReal

/- Codex B · Un mismo peso para cualquier destino, cualquier
   residuo inicial y cualquier fecha bastante grande. La longitud
   del bloque se fija antes de elegir ese peso. -/
namespace CodexBTodoBloque
open Salidas Reinicios CodexBMismoPaso CodexBBloque CodexBTrasladaBloque
open CodexBResiduoTrazo CodexBRelojMixto CodexBTrazo Finset
variable {x y d D w J K L r : ℕ}

def Sirve (J L D : ℕ) := J≤D ∧ ∀ a<2^J, ∃ z, z ≡ a [MOD 2^J] ∧ Bloque D z L

theorem corte (J L : ℕ) : ∃ D, Sirve J L D := by
  choose d t g using fun a=>coloca a J L
  let b := (range (2^J)).sup d
  refine ⟨max J b,le_max_left _ _,fun a p=>⟨a+2^J*t a,Nat.add_mul_mod_self_left _ _ _,?_⟩⟩
  have l : d a≤b := le_sup (f:=d) (mem_range.mpr p)
  exact fun i q=>despues ((g a).2 i q) (l.trans (le_max_right _ _))

theorem elige (h : Sirve J L D) (K r : ℕ) :
    ∃ z<modulo D K, z ≡ r [MOD modulo J K] ∧ Bloque D z L := by
  obtain ⟨a,t,g⟩ := h.2 _ (Nat.mod_lt r (by positivity))
  have u : a ≡ r [MOD 2^J] := t.trans (Nat.mod_mod r _)
  obtain ⟨b,f,k⟩ := Nat.chineseRemainder ((by decide : Nat.Coprime 2 3).pow D K) a r
  have l : b%modulo D K ≡ b [MOD 2^D*3^K] := Nat.mod_mod b _
  have i := (l.of_dvd (dvd_mul_right _ _)).trans f
  refine ⟨_,Nat.mod_lt b (by unfold modulo;positivity),?_,(cambia i).mpr g⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow J K)).mp
    ⟨(i.of_dvd (Nat.pow_dvd_pow 2 h.1)).trans u,(l.of_dvd (dvd_mul_left _ _)).trans k⟩

def TodosJuntos (J K L d w : ℕ) := ∀ r<modulo J K, ∀ y, y%3≠0 →
  ∃ x, 0<x ∧ x%modulo J K=r ∧ ∀ i≤L, Trazo d w (x+i) y

theorem transmite (h : Sirve J L D) (l : D≤d) (v : Universal D K d w) :
    TodosJuntos J K L d w := by
  intro r k y p
  obtain ⟨a,t,e,f⟩ := elige h K r
  obtain ⟨x,q,u,g⟩ := v a t y p
  have z : x ≡ a [MOD modulo D K] := Eq.trans u (Nat.mod_eq_of_lt t).symm
  have b : Bloque D x L := (cambia (z.of_dvd (dvd_mul_right _ _))).mpr f
  have c := z.of_dvd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 h.1) (3^K))
  refine ⟨x,q,Eq.trans (c.trans e) (Nat.mod_eq_of_lt k),fun i n=>?_⟩
  have m := despues (b i n) l
  exact ⟨m.1.symm.trans g.1,m.2.symm.trans g.2⟩

theorem simultaneo (J L : ℕ) : ∃ D, J≤D ∧ ∀ K n d,
    D+2*3^(K+D)+4*n≤d → TodosJuntos J K L d (D+1+n) := by
  obtain ⟨D,h⟩ := corte J L
  exact ⟨D,h.1,fun _ _ _ l=>transmite h (by omega) (suficiente l)⟩

end CodexBTodoBloque

#print axioms CodexBTodoBloque.corte
#print axioms CodexBTodoBloque.transmite
#print axioms CodexBTodoBloque.simultaneo

