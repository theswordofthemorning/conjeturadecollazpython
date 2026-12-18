import Tablas
/-!
Conecta los teoremas de Banthia y las rutas de COLA_LAZOS.
Los predicados usan el mapa ordinario, equivalente para reunión al
atajo por mismos_relojes. Las series de este archivo son reales.
-/
namespace Auditoria
open Finset Filter Topology CollatzLocal CollatzPosDens.Level.FixedTime Arbol Rutas
open scoped Classical
noncomputable section

def luz (F : ℕ → Prop) (n : ℕ) : ℝ := if F n then 1 else 0
def borde (F : ℕ → Prop) (q : ℕ) : Prop :=
  q % 24 = 19 ∧ ¬ (F (4*q-2) ↔ F (4*q-1))
def costeQ (B : ℕ → Prop) (q : ℕ) : ℝ := if B q then 1 / (q : ℝ) else 0

variable {F B : ℕ → Prop} {p : ℝ}

lemma luz_constante (hf : Estable F) (n : ℕ) : luz F (tmap n) = luz F n := by
  have e : F (tmap n) ↔ F n :=
    ⟨hf _ _ (un_paso n).simetria,hf _ _ (un_paso n)⟩
  simp [luz,e]

lemma fila_finita (hf : Estable F) (hs : Summable (costeQ (borde F))) :
    Fila (indices (luz F)) 24 19 := by
  have hi : Function.Injective (fun v : ℕ => 24*v+19) := fun _ _ e => Nat.mul_left_cancel (by decide : 0 < 24) (Nat.add_right_cancel e)
  unfold Fila Casi
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((hs.comp_injective hi).mul_left (24:ℝ))
  intro v
  simp only [Function.comp_apply]
  set q := 24*v+19
  have hq : 0 < q := by omega
  have hmod : q%24=19 := by omega
  have e : indices (luz F) q = luz F (4*q-2) := by
    rw [show 4*q-2=2*(2*q-1) by omega,pares (luz_constante hf)]
    rfl
  have e' : indices (luz F) (2*q) = luz F (4*q-1) := by
    unfold indices
    rw [show 2*(2*q)-1=4*q-1 by omega]
  rw [e,e']
  have u : 1 / ((v:ℝ)+1) ≤ 24 * (1 / (q:ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul,mul_one]
    exact_mod_cast (show q ≤ 24*(v+1) by omega)
  by_cases j : F (4*q-2) <;> by_cases k : F (4*q-1) <;>
    simp [luz,costeQ,borde,hmod,j,k] <;> simpa using u

lemma limite_impares (hp : Ceiling.CommonDensity F p) :
    Tendsto (fun n : ℕ => acum (fun i => indices (luz F) (i+1)) n / n)
      atTop (𝓝 p) := by
  refine (hp 2 1 (by decide)).congr' (Eventually.of_forall fun n => ?_)
  have e (i : ℕ) : 2*(i+1)-1 = 2*i+1 := by omega
  simp only [acum,indices,luz,e,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem frontera_diverge (hf : Estable F) (h1 : ¬ F 1) {x : ℕ}
    (hx : 0 < x) (h : F x) : ¬ Summable (costeQ (borde F)) := by
  intro hs
  obtain ⟨p,hp,hu,hpos,_⟩ := masa_estable hf h1
  have hm := hpos.mpr ⟨x,hx,h⟩
  have bin (i : ℕ) : indices (luz F) (i+1) = 0 ∨ indices (luz F) (i+1) = 1 := by
    unfold indices luz
    split <;> simp
  exact variacion_infinita bin hm hu (limite_impares hp)
    (transporte_19 (ley_indices (luz_constante hf)) (fila_finita hf hs))

theorem frontera_clase {x : ℕ} (hx : 0 < x) (h : ¬ SeUnen collatz x 1) :
    ¬ Summable (costeQ (borde (fun n => SeUnen collatz n x))) :=
  frontera_diverge (F := fun n => SeUnen collatz n x)
    (fun _ _ e j => e.simetria.transita j) (fun e => h e.simetria) hx (.reflexiva _ _)

theorem padre_serie (u : ℕ) {r : ℕ} (hr : 1 < r) :
    Retira u r ↔ Summable (costeQ (borde (Marca u r))) := by
  rw [retirar_iff u hr]
  constructor
  · intro h
    have no (q : ℕ) : ¬ borde (Marca u r) q := by
      rintro ⟨hq,hb⟩
      exact hb (iff_of_false (h _ (by omega)) (h _ (by omega)))
    unfold costeQ
    simp [no]
  · intro hs x hx h
    exact frontera_diverge (marca_estable u r) (base_fuera u hr) hx h hs

theorem suma_subconjunto (h : ∀ q, F q → B q) (hs : Summable (costeQ B)) :
    Summable (costeQ F) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro q
    unfold costeQ
    split <;> positivity
  · intro q
    by_cases e : F q
    · simp [costeQ,e,h q e]
    · simp only [costeQ, e,ite_false]
      split <;> positivity

theorem descarta_212383 (pend : ∀ q, borde (Marca 589824 212383) q → B q)
    (hs : Summable (costeQ B)) : Retira 589824 212383 :=
  (padre_serie _ (by decide : 1 < 212383)).mpr (suma_subconjunto pend hs)

def Separados (q : ℕ) : Prop := q%24=19 ∧ ¬ SeUnen collatz (4*q-2) (4*q-1)

theorem global (pend : ∀ q, Separados q → B q) (hs : Summable (costeQ B)) :
    ∀ x : ℕ, 0 < x → SeUnen collatz x 1 := by
  intro x hx
  by_contra h
  apply frontera_clase hx h
  refine suma_subconjunto ?_ hs
  rintro q ⟨hq,hb⟩
  apply pend q
  refine ⟨hq,fun e => hb ?_⟩
  exact ⟨fun j => e.simetria.transita j,fun j => e.transita j⟩

#print axioms frontera_diverge
#print axioms frontera_clase
#print axioms padre_serie
#print axioms descarta_212383
#print axioms global
end
end Auditoria
