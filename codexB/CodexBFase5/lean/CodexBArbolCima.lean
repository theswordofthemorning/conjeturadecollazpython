import CodexBTraslado
import CodexBCertificadoLocal

/- Codex B · El árbol completo que sale justo por el próximo entero.
   Si es corto, levantar la cima no añade ni pierde antecesores. -/
namespace CodexBArbolCima
open Salidas Reinicios CodexBTraslado CodexBPrimerExceso CodexBCertificadoLocal
variable {b c H k i j x y z u v : ℕ}

def Zona (b x : ℕ) := Sale b x (b+1)
def Llega (b i x : ℕ) := iterar i x=b+1 ∧ ∀ j<i, iterar j x≤b

theorem tope (e : Zona b x) : x≤b+1 := by
  cases e <;> omega

theorem pos (e : Zona b x) : 0<x := by
  by_contra! h
  have z (i : ℕ) : iterar i 0=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterar,show T 0=0 by decide,ih]
  obtain ⟨i,d,_⟩ := hasta e
  rw [show x=0 by omega,z] at d
  omega

theorem fin (p : Llega b i x) : Zona b x :=
  desde p.2 (by rw [p.1];exact Sale.fuera (by omega))

theorem fin_mas (p : Llega b (i+1) x) : Llega b i (T x) :=
  ⟨p.1,fun j h=>p.2 (j+1) (by omega)⟩

theorem menos (h : 0<H) (a : Corto b H) (g : Llega b i x) : i<H := by
  by_cases p : i=0
  · omega
  exact a x (g.2 0 (by omega)) (fin g) i g.1 g.2

theorem fecha (h : 0<H) (a : Corto b H) (e : Zona b x) :
    ∃ i, i<H ∧ Llega b i x := by
  obtain ⟨i,t⟩ := hasta e
  exact ⟨i,menos h a t,t⟩

theorem a_tiempo (a : 3^(H+H)<b+1) (l : i≤H) (e : iterar i x=b+1)
    (t : c=b+3^H*k) :
    Llega c i (x+paso H i x*k) ↔ Llega b i x := by
  induction i generalizing x with
  | zero =>
    have g : x=b+1 := e
    simp [Llega,iterar,g,CodexBTraslado.paso,peso,t,add_right_comm]
  | succ i ih =>
    have m : x+paso H (i+1) x*k≤c ↔ x≤b := by
      have f := orden a (cima (b+1) H k)
        (show Par (b+1) H k x (x+paso H (i+1) x*k) from ⟨_,l,e,rfl⟩)
      omega
    have g := ih (x:=T x) (by omega) e
    have s (d z : ℕ) : Llega d (i+1) z ↔ z≤d ∧ Llega d i (T z) := by
      refine ⟨fun u=>⟨u.2 0 (by omega),fin_mas u⟩,?_⟩
      rintro ⟨q,w⟩
      refine ⟨w.1,fun j h=>?_⟩
      cases j with
      | zero => exact q
      | succ j => exact w.2 j (by omega)
    rw [s,s,m,avanza l,g]

theorem sin_largas (a : 3^(H+H)<b+1) (h : 0<H) (r : Corto b H)
    (t : c=b+3^H*k) : Corto c H := by
  intro z _ _ i e f
  by_contra! m
  obtain ⟨d,q⟩ := Nat.exists_eq_add_of_le m
  rw [add_comm] at q
  rw [q,sumar] at e
  have w : Llega c H (iterar d z) :=
    ⟨e,fun j l=>by rw [←sumar];exact f _ (by omega)⟩
  rw [t,add_right_comm] at e
  obtain ⟨y,u,v⟩ := baja a (le_refl H) e
  rw [v] at w
  exact (lt_irrefl H) (menos h r ((a_tiempo a (le_refl H) u t).mp w))

theorem completo (a : 3^(H+H)<b+1) (h : 0<H) (r : Corto b H)
    (t : c=b+3^H*k) (e : Zona c u) :
    ∃ x, Zona b x ∧ Par (b+1) H k x u := by
  obtain ⟨i,l,w⟩ := fecha h (sin_largas a h r t) e
  have m := w.1
  rw [t,add_right_comm] at m
  obtain ⟨x,d,p⟩ := baja a l.le m
  rw [p] at w
  exact ⟨x,fin ((a_tiempo a l.le d t).mp w),i,l.le,d,p⟩

end CodexBArbolCima

#print axioms CodexBArbolCima.fecha
#print axioms CodexBArbolCima.a_tiempo
#print axioms CodexBArbolCima.sin_largas
#print axioms CodexBArbolCima.completo
