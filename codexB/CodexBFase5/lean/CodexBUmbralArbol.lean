import CodexBPrimerRecord

/- Codex B · Un mismo orden para todos los cortes interiores.
   F K t i x es la copia del origen x que llega a fecha i.
   Se usa b como cota universal de los pesos. -/
namespace CodexBUmbralArbol
open Salidas Reinicios CodexBArbolCima CodexBTraslado CodexBPesoArbol
open CodexBPodaRecord CodexBPrecioTecho CodexBOrdenPoda
variable {b K t i j k x y p u : ℕ}

def F (K t i x : ℕ) := x+paso K i x*t
def Grande (b K t : ℕ) := b<K ∧ b<t

theorem F0 (K t x : ℕ) : F K t 0 x=x+3^K*t := by simp [F,CodexBTraslado.paso,peso]

theorem Grande.escala (g : Grande b K t) : b<3^(K-b)*t :=
  g.2.trans_le (Nat.le_mul_of_pos_left _ (by positivity))

theorem Grande.orden (g : Grande b K t) (f : Llega b i x) (d : Llega b j y) :
    F K t j y<F K t i x ↔ Mejora x i y j :=
  arbol (universal b) g.1.le g.escala f d

theorem Grande.levanta (g : Grande b K t) (h : Entrada b i x) :
    Llega (b+3^K*t) i (F K t i x) :=
  (solo_records (universal b) g.1 g.escala).mpr ⟨x,h,rfl⟩

theorem Grande.baja (g : Grande b K t) (e : Llega (b+3^K*t) i u) :
    ∃ x, Entrada b i x ∧ u=F K t i x :=
  (solo_records (universal b) g.1 g.escala).mp e

theorem Grande.sufijo (g : Grande b K t) (e : Llega b i x) (l : j≤ i) :
    iterar j (F K t i x)=F K t (i-j) (iterar j x) := by
  induction j generalizing x i with
  | zero => simp [iterar]
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      have h := ((universal b) e).trans g.1.le
      have q : T (F K t (i+1) x)=F K t i (T x) := un_paso h _
      rw [iterar,q,ih (fin_mas e) (by omega),Nat.succ_sub_succ]
      rfl

def Rama (b k p i x : ℕ) : Prop :=
  Entrada b i x ∧ 0< i ∧ ∀ j< i, Mejora p k (iterar j x) (i-j)

def Cabeza (b k p i x : ℕ) : Prop :=
  Rama b k p i x ∧ ∀ j y, Rama b k p j y → ¬Mejora x i y j

theorem original (h : Entrada b i x) : Llega b i x := ((entrada _ _ _).mp h).1

theorem rama_raiz (b i x : ℕ) :
    Rama b 0 (b+1) i x ↔ Entrada b i x ∧ 0< i := by
  refine ⟨fun h=>⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨e,u⟩
  have g : Grande b (b+1) (b+1) := ⟨by omega,by omega⟩
  have d := original e
  have v := g.levanta e
  refine ⟨e,u,fun j l=>?_⟩
  have s : Llega b (i-j) (iterar j x) := cola (by rwa [Nat.add_sub_of_le l.le])
  rw [←g.orden (show Llega b 0 (b+1) from ⟨rfl,by simp⟩) s,←g.sufijo d l.le,F0]
  have := v.2 j l
  omega

end CodexBUmbralArbol

#print axioms CodexBUmbralArbol.Grande.orden
#print axioms CodexBUmbralArbol.Grande.sufijo
#print axioms CodexBUmbralArbol.rama_raiz
