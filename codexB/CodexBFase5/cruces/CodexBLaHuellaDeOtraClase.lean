import CodexBTamanoEnCadaFranja

/- Codex B · R298. Si hay otra clase, en cada franja y cada
   resto hay que excluir muchas posiciones para quedarse con
   una sola clase. Se admite cambiar el centro y el resto. -/
namespace CodexBLaHuellaDeOtraClase
open Finset Classical
open CodexBCopiaDeTodosLosConos (banda Reparte todos miembros)
open CodexBTamanoEnCadaFranja (Cota minimo)
open CodexBUnidadConEtiqueta (existe clase)
open IgualdadIdentitaria (Identicos Collatz llega_a_1_iff identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {M a m Y y C p q K L : ℕ} {F : ℕ → Prop}
set_option maxHeartbeats 1950000

def QuedaUna (s : Finset ℕ) (F : ℕ → Prop) :=
  ∀ x∈s, ∀ z∈s, ¬F x → ¬F z → Identicos x z

noncomputable def faltan (s : Finset ℕ) (F : ℕ → Prop) := #(s.filter F)

def HayPocas (M m p q : ℕ) := ∀ B R : ℕ, ∃ Y a, ∃ F : ℕ → Prop,
  R<Y ∧ a<M ∧ QuedaUna (banda M a m Y) F ∧ B*(faltan (banda M a m Y) F)^q < Y^p

theorem distinto (h : ¬Collatz) : ∃ y, y%3≠0 ∧ ¬Identicos y 1 := by
  unfold Collatz at h
  push Not at h
  obtain ⟨x,p,g⟩ := h
  obtain ⟨z,_,r,_,v,_⟩ := existe (show 0<x by omega)
  exact ⟨z,v,fun t=>g ((llega_a_1_iff x).mpr (identicos_trans (clase r) t))⟩

theorem descarta {s : Finset ℕ} (h : ¬Identicos y 1) (u : QuedaUna s F) :
    (∀ x∈s, Identicos y x → F x) ∨ (∀ x∈s, Identicos 1 x → F x) := by
  by_cases e : ∀ x∈s, Identicos y x → F x
  · exact .inl e
  push Not at e
  obtain ⟨x,t,g,d⟩ := e
  right
  intro z l v
  by_contra r
  exact h (identicos_trans g (identicos_trans (u x t z l d r) (identicos_symm v)))

theorem resto (g : Cota p q K L) (r : Reparte M m C) (l : a<M)
    (e : y%3≠0) (h : ¬Identicos y 1) (b : 43*y≤Y/C)
    (u : QuedaUna (banda M a m Y) F) :
    L^q*(Y/C)^p < (5*K*faltan (banda M a m Y) F)^q*(43*y)^p := by
  rcases descarta h u with v|v
  · exact minimo g r l e b v
  have t := minimo g r l (by decide : 1%3≠0) (by omega) v
  exact t.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem elimina_division {z : ℕ} (c : 0<C) (o : 0<L) (f : C≤Y)
    (b : L^q*(Y/C)^p < (5*K*z)^q*(43*y)^p) :
    Y^p<((2*C)^p*(5*K)^q*(43*y)^p)*z^q := by
  have t := Nat.lt_mul_div_succ Y c
  have w : Y≤2*C*(Y/C) := by
    apply t.le.trans
    rw [mul_assoc,mul_left_comm 2 C]
    exact Nat.mul_le_mul_left C (by have := Nat.div_pos f c; omega)
  calc
    _ ≤ (2*C)^p*(Y/C)^p := by rw [←mul_pow]; exact Nat.pow_le_pow_left w _
    _ < (2*C)^p*((5*K*z)^q*(43*y)^p) := Nat.mul_lt_mul_of_pos_left
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<L^q)).trans_lt b) (by positivity)
    _ = _ := by rw [mul_pow (5*K)];ring

theorem huella (g : Cota p q K L) (o : 0<L) (c : 0<M) (u : 0<m) (h : ¬Collatz) :
    ∃ B R : ℕ, ∀ Y>R, ∀ a<M, ∀ F, QuedaUna (banda M a m Y) F →
      Y^p < B*(faltan (banda M a m Y) F)^q := by
  obtain ⟨C,t,r⟩ := todos c u
  obtain ⟨y,e,v⟩ := distinto h
  refine ⟨(2*C)^p*(5*K)^q*(43*y)^p,43*y*C+C,?_⟩
  intro Y f a l F s
  have b : 43*y≤Y/C := (Nat.le_div_iff_mul_le t).mpr (by omega)
  exact elimina_division t o (by omega) (resto g r l e v b s)

theorem una_franja (q0 : 0<q) (g : Cota p q K L) (o : 0<L) (c : 0<M) (u : 0<m) :
    Collatz ↔ HayPocas M m p q := by
  constructor
  · intro h B R
    refine ⟨R+1,0,fun _=>False,by omega,c,?_,?_⟩
    · intro x a z b _ _
      have p₁ := ((miembros u).mp a).2.1
      have p₂ := ((miembros u).mp b).2.1
      exact identicos_trans ((llega_a_1_iff _).mp (h _ (by omega)))
        (identicos_symm ((llega_a_1_iff _).mp (h _ (by omega))))
    simp [faltan,zero_pow q0.ne']
  intro d
  by_contra h
  obtain ⟨B,R,v⟩ := huella g o c u h
  obtain ⟨Y,a,F,t,l,k,e⟩ := d B R
  exact (v _ t _ l _ k).not_ge e.le

end CodexBLaHuellaDeOtraClase
#print axioms CodexBLaHuellaDeOtraClase.distinto
#print axioms CodexBLaHuellaDeOtraClase.descarta
#print axioms CodexBLaHuellaDeOtraClase.resto
#print axioms CodexBLaHuellaDeOtraClase.elimina_division
#print axioms CodexBLaHuellaDeOtraClase.huella
#print axioms CodexBLaHuellaDeOtraClase.una_franja

