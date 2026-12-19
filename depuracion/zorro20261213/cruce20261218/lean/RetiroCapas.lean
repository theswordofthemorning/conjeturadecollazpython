import PrimeraCapa

/-!
  La serie se toma en el origen u, con un solo cargo por origen.
  Para cada tabla admisible basta resolver el problema sobre la punta
  del primer nivel distinto, admitiendo un resto de serie finita.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango
variable {L : ℕ}
variable (R : Tabla)
open Auditoria.Paso

theorem doble (hf : Estable F) (h1 : ¬F 1) (hx : 0<x) (h : F x) :
    ¬ Summable (costeQ (Cerro R F)) ∧ ¬ Summable (costeQ (Cerro R (fun n => ¬F n))) := by
  obtain ⟨p,hp,h2,hpos,_⟩ := masa_estable hf h1
  exact direcciones R (Franja.estable hf) hp (hpos.mpr ⟨x,hx,h⟩) h2

theorem retiro (ha : 1<a) (b : ℕ) : Retira b a ↔ Summable (costeQ (Cerro R (Marca b a))) := by
  rw [retirar_iff b ha]
  constructor
  · intro h
    refine Franja.nula ?_
    rintro u ⟨hv,_,j,hj,_⟩
    exact h _ hj.pos (inicial R _ hv)
  exact fun hs _ hx h => (doble R (marca_estable b a) (base_fuera b ha) hx h).1 hs

theorem contrario (ha : 1<a) (b : ℕ) :
    Retira b a ↔ Summable (costeQ (Cerro R (fun n => ¬Marca b a n))) := by
  rw [retirar_iff b ha]
  constructor
  · intro h
    refine Franja.nula ?_
    rintro u ⟨_,_,j,hj,he⟩
    exact he (h _ (hj.pos.trans_le (Franja.alza _ _)))
  exact fun hs _ hx h => (doble R (marca_estable b a) (base_fuera b ha) hx h).2 hs

def pendiente (u : ℕ) := ∃ j, Prueba R u j ∧ ¬SeUnen collatz u (lift (cima R u j) u)

theorem universal :
    (∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x=1) ↔ Summable (costeQ (pendiente R)) := by
  constructor
  · intro h
    refine Franja.nula ?_
    rintro u ⟨j,hj,he⟩
    exact he (((vuelta _).mpr (h _ hj.pos)).transita
      ((vuelta _).mpr (h _ (hj.pos.trans_le (Franja.alza _ _)))).simetria)
  intro hs x hx
  apply (vuelta _).mp
  by_contra he
  have hf : Estable (fun n => SeUnen collatz n x) := fun _ _ e h => e.simetria.transita h
  apply (doble R hf (fun e => he e.simetria) hx (.reflexiva _ _)).1
  refine suma_subconjunto ?_ hs
  rintro u ⟨hv,_,j,hj,he⟩
  exact ⟨j,hj,fun h => he (h.simetria.transita (inicial R (F:=fun n => SeUnen collatz n x) u hv))⟩

theorem visita (ha : 8<a) (hu : ¬3 ∣ a) :
    ¬ Summable (costeQ (Cerro R (Pasa a))) ∧
    ¬ Summable (costeQ (Cerro R (fun n => ¬Pasa a n))) := by
  obtain ⟨p,hp,h1,h2⟩ := densidades ha hu
  exact direcciones R (m:=a+1) (fun n hn => paso_T (by omega)) hp h1 h2

theorem paso_forzado (ha : 8<a) (hu : ¬3 ∣ a) :
    ¬Summable (costeQ (fun u => ∃ j, Prueba R u j ∧ ¬SinPaso a u (lift (cima R u j) u))) := by
  intro hs
  apply (visita R ha hu).1
  refine suma_subconjunto ?_ hs
  rintro u ⟨hv,_,j,hj,he⟩
  exact ⟨j,hj,fun h => he ((Auditoria.Paso.conserva h).mp (inicial R _ hv))⟩

theorem piloto (t : ℕ) :
    ¬ Summable (costeQ (Cerro R (Pasa (212383+589824*t)))) ∧
    ¬ Summable (costeQ (Cerro R (fun n => ¬Pasa (212383+589824*t) n))) :=
  visita R (by omega) (by omega)

end
#print axioms retiro
#print axioms contrario
#print axioms universal
#print axioms visita
#print axioms paso_forzado
#print axioms piloto
end CapasAltas
