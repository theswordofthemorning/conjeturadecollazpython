import TodasJuntas
import PasoNecesario

/-!
  El criterio por color del mínimo y el criterio universal piden sólo una
  familia fusionada frente a un punto. Las dos direcciones de la serie
  por color se pueden usar por separado. La barrera de Victus 2 persiste.
-/
namespace Franja
open Auditoria Auditoria.Paso CollatzLocal CollatzLocal.Narrow.TailDensity
open scoped Classical
variable {F : ℕ → Prop} {u a m x : ℕ}

theorem estable (hf : Estable F) : After 0 F :=
  fun n _ => ⟨hf _ _ (un_paso n).simetria,hf _ _ (un_paso n)⟩

theorem doble (hf : Estable F) (h1 : ¬F 1) (hx : 0<x) (h : F x)
    (hm : 0<m) (D B : ℕ) :
    ¬ Summable (costeQ (Difiere F m D B)) ∧
    ¬ Summable (costeQ (Difiere (fun n => ¬F n) m D B)) := by
  obtain ⟨p,hp,h2,hpos,_⟩ := masa_estable hf h1
  exact ambas (estable hf) hp (hpos.mpr ⟨x,hx,h⟩) h2 hm (Or.inl rfl) D B

theorem nula {P : ℕ → Prop} (h : ∀ n, ¬P n) : Summable (costeQ P) := by
  unfold costeQ
  simp [h]

theorem por_fuera (ha : 1<a) (hm : 0<m) (u D B : ℕ) :
    Retira u a ↔ Summable (costeQ (Difiere (Marca u a) m D B)) := by
  rw [retirar_iff u ha]
  constructor
  · intro h
    exact nula (fun _ e => h _ e.1 e.2.2.1)
  exact fun hs _ hx h => (doble (marca_estable u a) (base_fuera u ha) hx h hm D B).1 hs

theorem por_dentro (ha : 1<a) (hm : 0<m) (u D B : ℕ) :
    Retira u a ↔ Summable (costeQ (Difiere (fun n => ¬Marca u a n) m D B)) := by
  rw [retirar_iff u ha]
  constructor
  · intro h
    exact nula (fun n e => e.2.2.2 (h (Centro D n) (by unfold Centro; omega)))
  exact fun hs _ hx h => (doble (marca_estable u a) (base_fuera u ha) hx h hm D B).2 hs

def Falla (m D B x : ℕ) :=
  0<x ∧ Reunion m D B x ∧ ¬SeUnen collatz x (Centro D x)

theorem total (hm : 0<m) (D B : ℕ) :
    (∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1) ↔ Summable (costeQ (Falla m D B)) := by
  constructor
  · intro h
    refine nula ?_
    rintro x ⟨hx,_,he⟩
    apply he
    exact ((vuelta x).mpr (h x hx)).transita
      ((vuelta _).mpr (h (Centro D x) (by unfold Centro; omega))).simetria
  intro hs x hx
  apply (vuelta x).mp
  by_contra he
  have hf : Estable (fun n => SeUnen collatz n x) := fun _ _ e h => e.simetria.transita h
  apply (doble hf (fun e => he e.simetria) hx (.reflexiva _ _) hm D B).1
  refine suma_subconjunto ?_ hs
  rintro n ⟨hn,hr,h,ht⟩
  exact ⟨hn,hr,fun e => ht (e.simetria.transita h)⟩

theorem paso (ha : 8<a) (hu : ¬3 ∣ a) (hm : 2≤m) (D B : ℕ) :
    ¬ Summable (costeQ (Difiere (Pasa a) m D B)) ∧
    ¬ Summable (costeQ (Difiere (fun n => ¬Pasa a n) m D B)) := by
  obtain ⟨p,hp,h1,h2⟩ := densidades ha hu
  have hf : After (a+1) (Pasa a) := fun n hn => paso_T (by omega)
  exact ambas hf hp h1 h2 (by omega) (Or.inr hm) D B

theorem obligacion (ha : 8<a) (hu : ¬3 ∣ a) (hm : 2≤m) (D B : ℕ) :
    ¬ Summable (costeQ (fun x => 0<x ∧ Reunion m D B x ∧ ¬SinPaso a x (Centro D x))) := by
  intro hs
  apply (paso ha hu hm D B).1
  refine suma_subconjunto ?_ hs
  rintro x ⟨hx,hr,h,ht⟩
  exact ⟨hx,hr,fun e => ht ((conserva e).mp h)⟩

theorem todo_padre (ha : 8<a) (hi : a%2=1) (hm : 2≤m) (D B : ℕ) :
    ¬ Summable (costeQ (fun x => 0<x ∧ Reunion m D B x ∧ ¬SinPaso (blanco a) x (Centro D x))) := by
  apply obligacion _ (valida hi).2.1 hm
  unfold blanco CollatzPosDens.Level.FixedTime.tmap
  split_ifs <;> omega

#print axioms estable
#print axioms doble
#print axioms nula
#print axioms por_fuera
#print axioms por_dentro
#print axioms total
#print axioms paso
#print axioms obligacion
#print axioms todo_padre
end Franja
