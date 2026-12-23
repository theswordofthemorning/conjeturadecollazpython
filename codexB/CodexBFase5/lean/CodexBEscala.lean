import CodexBVuelta

/- Codex B · Leer filas completas del techo por residuos.
   La segunda reducción usa los dos pasos impares antes de 2n. -/
namespace CodexBEscala
open Salidas CodexBVisita CodexBFila CodexBPrimerExceso CodexBTechoFisico
open CodexBPermanencia CodexBFinito
variable {x z y w b n : ℕ}

/-- El antecesor dentro de la caja es forzoso en la parte alta. -/
theorem atras (p : b<2*y)
    (q : x%2=1) (e : T x=y) (k : z≤b) (u : T z=y) : z=x := by
  unfold T at e u
  split_ifs at * <;> omega

theorem camino {i : ℕ} (e : iterar i z=y) (k : ∀ j<i, iterar j z≤b)
    (u : z<y) (p : b<2*y) (q : x%2=1) (t : T x=y) :
    ∃ d, iterar d z=x ∧ ∀ j<d, iterar j z≤b := by
  cases i with
  | zero => change z=y at e;omega
  | succ i =>
    rw [CodexBVisita.paso] at e
    have a := k i (by omega)
    exact ⟨i,atras p q t a e,
      fun j h=>k j (by omega)⟩

theorem interior {i : ℕ} (a : Admite x) (k : b<2*x)
    (e : iterar i z=x) (g : ∀ j<i, iterar j z≤b) (m : z<x) : False := by
  cases i with
  | zero => change z=x at e;omega
  | succ i =>
    have v := g i (by omega)
    rw [CodexBVisita.paso] at e
    unfold Admite at a
    unfold T at e
    split at e <;> omega

theorem una (a : Admite x) (g : x≤b) (q : b<T x) : Activo b x := by
  have t := a.1
  refine ⟨T x,by omega,g,Sale.dentro g (Sale.fuera q),?_⟩
  intro z _ m p
  obtain ⟨i,e,k⟩ := hasta p
  obtain ⟨j,w,h⟩ := camino e k (by omega) (by omega) t rfl
  exact interior a (by unfold T at q;split at q <;> omega) w h m

theorem dos (a : Admite x) (g : x≤b) (q : b<2*x)
    (l : T x≤b) (h : T x%2=1) (r : b<T (T x)) : Activo b x := by
  have t := a.1
  have u : x<T x := by unfold T;split <;> omega
  refine ⟨T (T x),by omega,g,Sale.dentro g (Sale.dentro l (Sale.fuera r)),?_⟩
  intro z _ m p
  obtain ⟨i,e,k⟩ := hasta p
  obtain ⟨j,w,f⟩ := camino e k (by omega) (by omega) h rfl
  obtain ⟨_,v,s⟩ := camino w f (by omega) (by omega) t rfl
  exact interior a q v s m

theorem alcanza {d : ℕ} (l : 0<z) (m : z<x) (p : iterar d z=x)
    (f : ∀ j<d, iterar j z≤b) : ¬Activo b x := by
  rintro ⟨y,_,_,r,g⟩
  exact g _ l m (desde f (by rwa [p]))

theorem cae {d : ℕ} (l : 0<iterar d x) (m : iterar d x<x)
    (f : ∀ j<d, iterar j x≤b) : ¬Activo b x := by
  rintro ⟨y,_,_,r,g⟩
  exact g _ l m (tras f r)

theorem coincide (a : Fila n) (r : Activo (2*n-1) x) (t : ¬Activo (2*n) x) :
    G n=x := by
  have h : n%3=1 := a
  exact (aplica a).mpr ⟨a,r,by rwa [show 2*n-1+1=2*n by omega]⟩

theorem recta (k : ℕ) (u : k%3≠1) : G (3*k+1)=4*k+1 := by
  by_cases w : k=0
  · subst k
    exact contraste.1
  have a : T (4*k+1)=2*(3*k+1) := by unfold T;split <;> omega
  have r : T (T (4*k+1))=3*k+1 := by rw [a];simp [T]
  apply coincide (by unfold Fila;omega)
  · exact una (by unfold Admite;omega) (by omega) (by omega)
  apply cae (d:=2)
  · exact (by change 0<T (T (4*k+1));omega)
  · exact (by change T (T (4*k+1))<_ ;omega)
  intro i h
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · change 4*k+1≤_;omega
  change T (4*k+1)≤_
  omega

theorem primero (t : ℕ) :
    T (8*t+3)=12*t+5 ∧ T (12*t+5)=2*(9*t+4) ∧ T (2*(9*t+4))=9*t+4 := by
  unfold T
  split_ifs <;> omega

theorem rama (t : ℕ) (u : t%4=3) : G (9*t+4)=9*t+4 := by
  obtain ⟨a,b,c⟩ := primero t
  apply coincide (by unfold Fila;omega)
  · apply dos (by unfold Admite;omega) (by omega) (by omega)
    all_goals unfold T;split_ifs <;> omega
  apply alcanza (d:=3) (z:=8*t+3) (by omega) (by omega)
  · change T (T (T (8*t+3)))=_
    rw [a,b,c]
  intro i h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · change 8*t+3≤_;omega
  · change T (8*t+3)≤_;omega
  change T (T (8*t+3))≤_
  rw [a,b]

theorem segundo (t : ℕ) : G (9*t+4)≤9*t+4 := by
  let n := 9*t+4
  have h : Fila n := by unfold Fila n;omega
  obtain ⟨_,⟨y,a⟩,q⟩ := asociado h
  obtain ⟨r,s,_⟩ := primero t
  have e : 2*n-1+1=2*n := by unfold n;omega
  have k : Sale (2*n-1) (8*t+3) (2*n) := by
    apply Sale.dentro (by unfold n;omega)
    rw [r]
    apply Sale.dentro (by unfold n;omega)
    rw [s]
    exact Sale.fuera (by unfold n;omega)
  change G n≤n
  by_contra! f
  by_cases w : y=2*n
  · subst y
    exact a.2.2.2 _ (by omega) (by have q : 8*t+3≤n := by unfold n;omega
                                   exact q.trans_lt f) k
  have j := (rival a q (by omega)).1
  have p := retorno j
  rw [e,show T (2*n)=n by simp [T]] at p
  exact a.2.2.2 _ (by unfold n;omega) f p

theorem recta_iff (k : ℕ) : G (3*k+1)=4*k+1 ↔ k%3≠1 := by
  constructor
  · intro e g
    have y := segundo (k/3)
    rw [show 9*(k/3)+4=3*k+1 by omega] at y
    omega
  exact recta k

end CodexBEscala

#print axioms CodexBEscala.recta
#print axioms CodexBEscala.rama
#print axioms CodexBEscala.segundo
#print axioms CodexBEscala.recta_iff
