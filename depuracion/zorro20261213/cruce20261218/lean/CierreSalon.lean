import DespuesDelCorte

/-!
  El mismo origen del criterio de retiro. En cada rama se usa su propia
  altura para medir la duración de la observación prolongada.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

open TresPistas Fibras Franja RelojesLibres Auditoria.Paso Fuse Fuse.Linear
variable {B D : ℕ} {δ : ℝ}

def ALaVez (d : ℕ) (s : Finset Pt) (x : ℕ) :=
  ∀ p∈s, Recorrido d (lift p x)

theorem fuera (hd : 0<d) (s : Finset Pt) :
    Summable (costeQ (fun x => ¬ALaVez d s x)) := by
  unfold ALaVez
  push Not
  exact finita (Q:=fun p x => ¬Recorrido d (lift p x)) s
    (fun p _ => afina (todas hd) (by positivity : 0<3^p.1) p.2)

theorem costura_larga (ha : 1<a) (hm : 0<m) (hd : 0<d) (w D B : ℕ) :
    Retira w a ↔ Summable (costeQ (fun x =>
      ((Difiere (Marca w a) m D B x ∧ Todos (copia 6) 6 (1/64) (franja D) (plazo m x) x) ∧
        Sala (franja D) (plazo m x) x) ∧ ALaVez d (franja D) x)) :=
  (Baile.costura ha hm w D B).trans (conserva_iff (fuera hd (franja D)) _)

theorem todas_largas (hm : 0<m) (hd : 0<d) (D B : ℕ) :
    (∀ x : ℕ, 0<x → ∃ i : ℕ, collatz^[i] x = 1) ↔
    Summable (costeQ (fun x =>
      (Falla m D B x ∧ Sala (franja D) (plazo m x) x) ∧ ALaVez d (franja D) x)) :=
  (Baile.universal hm D B).trans (conserva_iff (fuera hd (franja D)) _)

def Dos (d x : ℕ) := Recorrido d x ∧ Recorrido d (x+1)

theorem poca (hd : 0<d) : Summable (costeQ (fun x => ¬Dos d x)) := by
  have hp := afina (todas hd) (by decide : 0<1) 1
  simpa only [Dos,one_mul,add_comm 1,not_and_or] using Fibras.serie_union (todas hd) hp

theorem r19 (hd : 0<d) (B : ℕ) :
    ¬Summable (costeQ (fun q => ((Parejas.a_tiempo B q ∧ AmbosLados 6 (1/64) q) ∧
      DosRamas (4*q-2)) ∧ Dos d (4*q-2))) :=
  fun h => Baile.fila_19 B
    ((conserva_iff (Q:=fun q => Dos d (4*q-2))
      (Parejas.traslado (F:=fun x => ¬Dos d x) (poca hd)) _).mpr h)

theorem visita (hd : 0<d) (he : 0<δ) (t B : ℕ) (s : Finset Pt) :
    ¬Summable (costeQ (fun q => (((borde (Pasa (212383+589824*t)) q ∧
      Barrera δ (Pasa (212383+589824*t)) B s q) ∧ AmbosLados 6 (1/64) q) ∧
      DosRamas (4*q-2)) ∧ Dos d (4*q-2))) :=
  fun h => Baile.barrera he t B s
    ((conserva_iff (Q:=fun q => Dos d (4*q-2))
      (Parejas.traslado (F:=fun x => ¬Dos d x) (poca hd)) _).mpr h)

theorem vecinos (hd : 0<d) (hr : r ∈ Raices.padres) (B : ℕ) :
    ¬Summable (costeQ (fun t =>
      (Vecinas 6 (1/64) r B t ∧ DosRamas (sitio (r-1) t)) ∧ Dos d (sitio (r-1) t))) :=
  fun h => Baile.vecino_real hr B
    ((conserva_iff (Q:=fun t => Dos d (sitio (r-1) t))
      (afina (poca hd) (by decide : 0<589824) (r-1)) _).mpr h)

#print axioms fuera
#print axioms costura_larga
#print axioms todas_largas
#print axioms poca
#print axioms r19
#print axioms visita
#print axioms vecinos
end
end Baile.Ruta
