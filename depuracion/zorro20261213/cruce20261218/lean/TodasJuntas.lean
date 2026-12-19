import AlturasAfines

/-!
  Una progresión en la que un bloque entero se fusiona y el hijo impar
  interior sigue a distancia grande. Los colores sólo intervienen en los
  dos puntos originales. El resto del test tiene plazo explícito.
-/
namespace Franja
open Finset Auditoria Fibras Salidas Fuse Fuse.Linear TresPistas
open CollatzLocal CollatzLocal.Narrow.TailDensity
open scoped Classical
variable {F : ℕ → Prop} {M m k D B x : ℕ} {p : ℝ}

def central (D : ℕ) : Pt := (1,3*D+2)
def franja (D : ℕ) := insert (central D) ((range (2*D+1)).image (fun j => ((0,j):Pt)))

theorem lectura (D x : ℕ) : lift (central D) x = Centro D x := by
  simp [central,lift,Centro,add_comm]

theorem miembro {j : ℕ} (hj : j ≤ 2*D) : (0,j) ∈ franja D :=
  mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)

def Reunion (m D B x : ℕ) :=
  let k := plazo m x
  (∀ j ≤ 2*D, Familia k x (0,j) (0,0)) ∧
  Lejanas B k x (0,0) (central D) ∧
  Rapido (Centro D x) ∧ ∀ j ≤ 2*D, Rapido (x+j)

theorem bloque_entero (hf : After M F) (hx : M*2^(plazo m x) ≤ x)
    (hs : Salta F D x) (ha : Aspecto (franja D) m B x) : Reunion m D B x := by
  have hu := miembro (D:=D) (Nat.zero_le _)
  have hv : central D ∈ franja D := mem_insert_self ..
  have he (j : ℕ) (hj : j ≤ 2*D) : ¬juntas (plazo m x) x (0,j) (central D) := by
    intro e
    have h := transmite hf hx e
    rw [lectura,levanta] at h
    exact hs.2.2 (h.mp (hs.2.1 j hj))
  have h0 := he 0 (Nat.zero_le _)
  have hc := dos_cubren ha.1 hu hv h0
  refine ⟨fun j hj => certifica ((hc _ (miembro hj)).resolve_right (he j hj)),
    (ha.2.2 _ hu _ hv).resolve_left h0,?_,?_⟩
  · rw [←lectura]
    exact ha.2.1 _ hv
  intro j hj
  rw [←levanta]
  exact ha.2.1 _ (miembro hj)

theorem sobra (hf : After M F) (hm : 0<m) (hc : M=0 ∨ 2≤m) (D B : ℕ) :
    Summable (costeQ (fun x => Salta F D x ∧ ¬ Reunion m D B x)) := by
  refine suma_subconjunto ?_ (serie_union (finito (M*M)) (excepciones hm B (franja D)))
  rintro x ⟨h,hn⟩
  rcases lt_or_ge x (M*M) with hx|hx
  · exact .inl hx
  exact .inr (fun ha => hn (bloque_entero hf (plazo_seguro hc hx) h ha))

def Difiere (F : ℕ → Prop) (m D B x : ℕ) :=
  0 < x ∧ Reunion m D B x ∧ F x ∧ ¬F (Centro D x)

theorem diverge (hf : After M F) (hp : Ceiling.CommonDensity F p)
    (h1 : 0<p) (h2 : p<1) (hm : 0<m) (hc : M=0 ∨ 2≤m) (D B : ℕ) :
    ¬ Summable (costeQ (Difiere F m D B)) := by
  intro hs
  apply interior hf hp h1 h2 D
  refine suma_subconjunto ?_ (serie_union hs (sobra hf hm hc D B))
  intro x h
  by_cases ht : Reunion m D B x
  · exact .inl ⟨h.1,ht,by simpa using h.2.1 0 (Nat.zero_le _),h.2.2⟩
  exact .inr ⟨h,ht⟩

theorem ambas (hf : After M F) (hp : Ceiling.CommonDensity F p)
    (h1 : 0<p) (h2 : p<1) (hm : 0<m) (hc : M=0 ∨ 2≤m) (D B : ℕ) :
    ¬ Summable (costeQ (Difiere F m D B)) ∧
    ¬ Summable (costeQ (Difiere (fun n => ¬F n) m D B)) :=
  ⟨diverge hf hp h1 h2 hm hc D B,
   diverge (fun n hn => not_congr (hf n hn)) (negativa hp) (by linarith)
    (by linarith) hm hc D B⟩

#print axioms lectura
#print axioms miembro
#print axioms bloque_entero
#print axioms sobra
#print axioms diverge
#print axioms ambas
end Franja
