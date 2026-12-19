import DescensoEnVentana
import PilotoFases

/-!
  Aplicaciones a las tres comparaciones distintas de Omar. En los
  criterios, el padre es el del mínimo. En la última comparación
  tomamos dos vecinos literales n−1,n con n del padre indicado.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

open Franja RelojesLibres Auditoria.Paso
variable {δ : ℝ}

def Sala (s : Finset Pt) (k x : ℕ) := ∀ p∈s, Patron k (lift p x)

theorem defecto (s : Finset Pt) (hm : 0<m) :
    Summable (costeQ (fun x => ¬ Sala s (plazo m x) x)) := by
  unfold Sala
  push Not
  exact finita (Q:=fun p x => ¬Patron (plazo m x) (lift p x)) s (fun p _ =>
    patron (Odd.pow (by decide : Odd 3)) p.2 hm)

theorem costura (ha : 1<a) (hm : 0<m) (w D B : ℕ) :
    Retira w a ↔ Summable (costeQ (fun x =>
      (Difiere (Marca w a) m D B x ∧ Todos (copia 6) 6 (1/64) (franja D) (plazo m x) x) ∧
      Sala (franja D) (plazo m x) x)) :=
  (permanente ha hm w D B).trans (conserva_iff (defecto (franja D) hm) _)

theorem universal (hm : 0<m) (D B : ℕ) :
    (∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1) ↔
    Summable (costeQ (fun x => Falla m D B x ∧ Sala (franja D) (plazo m x) x)) :=
  (Franja.total hm D B).trans (conserva_iff (defecto (franja D) hm) _)

theorem caida {p : Pt} (hp : p∈franja D) (hx : 0<x)
    (h : Sala (franja D) (plazo m x) x) (hn : suficienteLargo (plazo m x) n)
    (ht : i+n≤plazo m x) :
    iterar (i+n) (lift p x) < iterar i (lift p x) ∧
      400*Camaleonas.tramos n (iterar i (lift p x)) ≤ 161*n+350 :=
  (h p hp).bajan ((cabe hx m).trans (alza ..)) hn ht

def DosRamas (x : ℕ) := Patron (Nat.log 2 x) x ∧ Patron (Nat.log 2 x) (x+1)

theorem mal_par : Summable (costeQ (fun x => ¬DosRamas x)) := by
  have ht (c : ℕ) : Summable (costeQ (fun x => ¬Patron (Nat.log 2 x) (x+c))) := by
    simpa [plazo,Nat.add_comm c] using patron (by decide : Odd 1) c (by decide : 0<1)
  simpa [DosRamas,imp_iff_not_or] using serie_union (ht 0) (ht 1)

theorem fila_19 (B : ℕ) :
    ¬Summable (costeQ (fun q => (Parejas.a_tiempo B q ∧ AmbosLados 6 (1/64) q) ∧
      DosRamas (4*q-2))) :=
  fun hs => fila (d:=6) (ε:=1/64) (by decide) (by norm_num) (by norm_num) B
    ((conserva_iff (Q:=fun q => DosRamas (4*q-2)) (Parejas.traslado (F:=fun x => ¬DosRamas x) mal_par) _).mpr hs)

theorem barrera (hδ : 0<δ) (t B : ℕ) (s : Finset Pt) :
    ¬Summable (costeQ (fun q => ((borde (Pasa (212383+589824*t)) q ∧
      Barrera δ (Pasa (212383+589824*t)) B s q) ∧ AmbosLados 6 (1/64) q) ∧
      DosRamas (4*q-2))) :=
  fun hs => visitas (d:=6) (ε:=1/64) (by decide) (by norm_num) (by norm_num) hδ t B s
    ((conserva_iff (Q:=fun q => DosRamas (4*q-2)) (Parejas.traslado (F:=fun x => ¬DosRamas x) mal_par) _).mpr hs)

theorem vecino_real (hr : r ∈ Raices.padres) (B : ℕ) :
    ¬Summable (costeQ (fun t =>
      Vecinas 6 (1/64) r B t ∧ DosRamas (sitio (r-1) t))) :=
  fun hs => vecinos hr (by decide) (by norm_num) (by norm_num) B
    ((conserva_iff (Q:=fun t => DosRamas (sitio (r-1) t))
      (afina mal_par (by decide : 0<589824) (r-1)) _).mpr hs)

#print axioms defecto
#print axioms costura
#print axioms universal
#print axioms caida
#print axioms mal_par
#print axioms fila_19
#print axioms barrera
#print axioms vecino_real
end
end Baile
