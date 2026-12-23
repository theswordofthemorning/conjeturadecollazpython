import CodexBUnaPrecio

/- Codex B · Dos etiquetas para cada V clásica 2P, también para P impar.
   Cada una nació en T(x). Las dos empiezan con el mismo nombre. -/
namespace CodexBEtiquetasV
open Salidas Reinicios CodexBFranja CodexBFila CodexBPrimerExceso CodexBLecturaCima
open CodexBPrefijosPrecio CodexBCabezaRecord CodexBUmbralArbol CodexBCima
variable {x y P b j : ℕ}

def Uve (P : ℕ) := P%3=2
def ante (P : ℕ) := (2*P-1)/3

theorem vecino (h : Uve P) :
    0<ante P ∧ ante P<P ∧ ante P%2=1 ∧ T (ante P)=P := by
  unfold Uve at h
  unfold ante T
  split <;> omega

theorem sube_a (p : x<P) (e : T x=P) : Uve P ∧ x=ante P ∧ x%2=1 := by
  unfold Uve ante T at *
  split at e <;> omega

theorem cota {i : ℕ} (p : 0< i) (e : iterar i x=P)
    (g : ∀ n< i, iterar n x<P) (l : ∀ n< i, x≤ iterar n x) :
    Uve P ∧ x≤ante P := by
  cases i with
  | zero => omega
  | succ i =>
    rw [CodexBVisita.paso] at e
    obtain ⟨u,r,_⟩ := sube_a (g i (by omega)) e
    exact ⟨u,r ▸ l i (by omega)⟩

theorem bajo (w : Fisico P x) : Uve P ∧ Admite x ∧ x≤ante P := by
  obtain ⟨i,e,h⟩ := hasta w.2.2.1
  have a := w.1
  have m := w.2.1
  have g : 0< i := by by_contra! r;rw [show i=0 by omega,iterar] at e;omega
  have p := cota g e (fun n t=>by have := h n t;omega)
    (fun _ l=>primera w ⟨by omega,h⟩ l)
  exact ⟨p.1,admisible ⟨_,w⟩,p.2⟩

theorem copia (q : Izquierda b j x) : Admite x := by
  have g : Grande b (b+1) (6*(b+1)) := ⟨by omega,by omega⟩
  have a := admisible ⟨_,(raiz g).lider q⟩
  exact (CodexBEntornoZona.admite6 _ _ (dvd_mul_of_dvd_right
    (dvd_mul_right 6 (b+1)) (CodexBTraslado.paso (b+1) j x))).mp a

theorem bajo_precio (w : Precio P x) : Uve P ∧ Admite x ∧ x≤ante P := by
  obtain ⟨i,d,e⟩ := CodexBPrefijosPrecio.lider w
  have u := (datos d).1
  have a := sitio_primero d e
  have z := BasesPadres.positivo i _ u
  have p := cota (datos d).2.1 e
    (fun n t=>by have := a.2 n t;omega) (fun _ l=>sube d l.le)
  exact ⟨p.1,copia d,p.2⟩

theorem fisica (h : Uve P) : ∃! x, Fisico P x := by
  obtain ⟨a,l,_,e⟩ := vecino h
  have f : Sale (P-1) (ante P) P := .dentro (by omega) (by rw [e];exact .fuera (by omega))
  obtain ⟨x,g,_⟩ := CodexBPrimerExceso.lider a (by omega) f
  exact ⟨x,g,fun _ w=>dos_lideres w g⟩

theorem precio (h : Uve P) : ∃! x, Precio P x := by
  have a : 0<P := lt_trans (vecino h).1 (vecino h).2.1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  let K := b+1
  let t := 6*(b+1)
  have g : Grande b K t := ⟨by unfold K;omega,by unfold t;omega⟩
  let B := b+3^K*t
  have w : Uve (B+1) := by unfold Uve B t at *;rw [mul_left_comm];omega
  obtain ⟨c,l,_,e⟩ := vecino w
  obtain ⟨i,x,d⟩ := (raiz g).existe c (show ante (B+1)≤B by omega)
    (Sale.dentro (by omega) (by rw [e];exact .fuera (by omega : B<B+1)))
  have r : Precio (b+1) x := ⟨i,d⟩
  refine ⟨x,r,?_⟩
  intro y s
  obtain ⟨_,u,f⟩ := CodexBPrefijosPrecio.lider s
  obtain ⟨_,v,k⟩ := CodexBPrefijosPrecio.lider r
  exact (CodexBUnaPrecio.unica u v (f.trans k.symm)).1

theorem nace (p : Admite x) : Fisico (T x) x ∧ Precio (T x) x := by
  have a := (crece p.1).1
  have z : 0<x := by have := p.1;omega
  have w : Fisico (T x) x := by
    refine ⟨z,by omega,.dentro (by omega) (.fuera (by omega)),?_⟩
    intro y _ h r
    obtain ⟨i,e,g⟩ := hasta r
    cases i with
    | zero => change y=T x at e;omega
    | succ i =>
      rw [CodexBVisita.paso] at e
      have l := g i (by omega)
      have d := (sube_a (by omega) e).2.1.trans (sube_a a rfl).2.1.symm
      cases i with
      | zero => change y=x at d;omega
      | succ j =>
        rw [CodexBVisita.paso] at d
        have := g j (by omega)
        unfold Admite at p
        unfold T at a d this
        split_ifs at * <;> omega
  have q := CodexBUnaPrecio.impares w (show iterar 1 x=T x from rfl) (by decide)
    (by simp [peso,p.1]) (by have := p.1;unfold T;split <;> omega)
  exact ⟨w,1,q⟩

end CodexBEtiquetasV

#print axioms CodexBEtiquetasV.bajo
#print axioms CodexBEtiquetasV.bajo_precio
#print axioms CodexBEtiquetasV.fisica
#print axioms CodexBEtiquetasV.precio
#print axioms CodexBEtiquetasV.nace
