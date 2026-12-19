import TramosElegidos
import CriterioBloque
import SeparaFila
import FilaLibre

/-!
  Pruebas con el mismo reloj. La serie que debe divergir ante un
  mínimo conserva esa propiedad incluso si se piden frecuencias
  ordinarias en todas las ramas de la franja. La condición también
  se alcanza con las visitas certificadas de Victus 2.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

open Franja RelojesLibres Auditoria.Paso
variable {H P Q : ℕ → Prop} {s' : Finset Pt} {δ : ℝ}

theorem conserva_iff (hq : Summable (costeQ (fun x => ¬Q x))) (P : ℕ → Prop) :
    Summable (costeQ P) ↔ Summable (costeQ (fun x => P x ∧ Q x)) := by
  refine ⟨suma_subconjunto (fun _ h => h.1),fun hs => ?_⟩
  refine suma_subconjunto ?_ (serie_union hs hq)
  intro x h
  by_cases ht : Q x
  · exact Or.inl ⟨h,ht⟩
  exact Or.inr ht

def Todos (H : ℕ → Prop) (d : ℕ) (ε : ℝ) (s : Finset Pt) (k x : ℕ) :=
  ∀ p∈s, equilibrada H d ε k (lift p x)

theorem pocos (hp : ∀ n x, H (2^d*n+x) ↔ H x) (hd : 0<d)
    (he : 0<ε) (he' : ε≤2) (s : Finset Pt) (hm : 0<m) :
    Summable (costeQ (fun x => ¬ Todos H d ε s (plazo m x) x)) := by
  unfold Todos
  push Not
  exact finita (Q:=fun p x => ¬equilibrada H d ε (plazo m x) (lift p x)) s
    (fun p _ => desequilibrio hp hd he he' (Odd.pow (by decide : Odd 3)) p.2 hm)

theorem padre (ha : 1<a) (hm : 0<m) (hd : 0<d) (he : 0<ε) (he' : ε≤2)
    (w D B : ℕ) :
    Retira w a ↔ Summable (costeQ (fun x =>
      Difiere (Marca w a) m D B x ∧ Todos (copia d) d ε (franja D) (plazo m x) x)) :=
  (por_fuera ha hm w D B).trans
    (conserva_iff (pocos (repite d) hd he he' (franja D) hm) _)

theorem permanente (ha : 1<a) (hm : 0<m) (w D B : ℕ) :
    Retira w a ↔ Summable (costeQ (fun x =>
      Difiere (Marca w a) m D B x ∧ Todos (copia 6) 6 (1/64) (franja D) (plazo m x) x)) :=
  padre ha hm (by decide) (by norm_num) (by norm_num) w D B

def AmbosLados (d : ℕ) (ε : ℝ) (q : ℕ) :=
  let x := 4*q-2
  let k := Nat.log 2 x
  equilibrada (copia d) d ε k x ∧ equilibrada (copia d) d ε k (x+1)

theorem ambos (hd : 0<d) (he : 0<ε) (he' : ε≤2) :
    Summable (costeQ (fun x => ¬ AmbosLados d ε x)) := by
  have ht (c : ℕ) := desequilibrio (repite d) hd he he' (by decide : Odd 1)
    c (by decide : 0<1)
  simpa [plazo,AmbosLados,imp_iff_not_or,add_comm] using
    Parejas.traslado (serie_union (ht 0) (ht 1))

theorem fila (hd : 0<d) (he : 0<ε) (he' : ε≤2) (B : ℕ) :
    ¬Summable (costeQ (fun q => Parejas.a_tiempo B q ∧ AmbosLados d ε q)) :=
  fun h => Parejas.fila B ((conserva_iff (ambos hd he he') _).mpr h)

theorem visitas (hd : 0<d) (he : 0<ε) (he' : ε≤2) (hδ : 0<δ)
    (t B : ℕ) (s : Finset Pt) :
    ¬ Summable (costeQ (fun q => (borde (Pasa (212383+589824*t)) q ∧
      Barrera δ (Pasa (212383+589824*t)) B s q) ∧ AmbosLados d ε q)) :=
  fun h => RelojesLibres.piloto hδ t B s ((conserva_iff (ambos hd he he') _).mpr h)

theorem fila_padre (ha : 1<a) (hd : 0<d) (he : 0<ε) (he' : ε≤2) (hδ : 0<δ)
    (w B : ℕ) (s : Finset Pt) :
    Retira w a ↔ Summable (costeQ (fun q =>
      (borde (Marca w a) q ∧ Barrera δ (Marca w a) B s q) ∧ AmbosLados d ε q)) :=
  (RelojesLibres.padre hδ ha w B s).trans (conserva_iff (ambos hd he he') _)

#print axioms conserva_iff
#print axioms pocos
#print axioms padre
#print axioms permanente
#print axioms ambos
#print axioms fila
#print axioms visitas
#print axioms fila_padre
end
end Baile
