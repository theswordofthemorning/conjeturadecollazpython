/- La única flecha que puede salir de la región que alcanza s
   es la propia flecha de s. -/
import SubarbolGiroY
namespace CorteLocalY
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal
open ComponenteTerminal SumideroTerminal RecorteGiroY VisitaGiroY
open GiroY RedGiroY SustituirY SubarbolGiroY

variable {L H n m a c x y s t : Nat} {f : Nat → Nat} {D : Nat → Prop}

def Vecino (L H : Nat) (D : Nat → Prop) (s t : Nat) :=
  ∃ x, Conserva L D x ∧ Hojas H x s ∧ Hojas H x t

theorem estable (q : Flecha L H f x y) (u : x≠s) :
    Hacia L H f s x ↔ Hacia L H f s y := by
  refine ⟨fun v => ?_,Hacia.paso q⟩
  cases v with
  | fin => exact False.elim (u rfl)
  | paso w h => rwa [ComponenteTerminal.unica q w]

theorem constante (g : Giro a c n m)
    (p : ¬Vecino L H D (SustituirY.marca c n) (f (54*m+13))) (q : Conserva L D x) :
    Dentro L H x f (Hacia L H f (SustituirY.marca c n)) := by
  intro u v w r z
  by_cases h : u=SustituirY.marca c n
  · subst u
    obtain ⟨k,_,l,rfl⟩ := w
    have j := FuenteTerminal.indice l (fuente g).1
    rw [show 18*k+13=54*m+13 by omega] at z
    exact False.elim (p ⟨x,q,r,z⟩)
  exact estable w h

theorem uniforme (e : Selector f) (u : ∀ n, D n → n<L → Corta L H n)
    {P : Nat → Prop} (p : ∀ x, Conserva L D x → Dentro L H x f P)
    (z : Recorte L H D x y) : P (f x) ↔ P (f y) := by
  induction z with
  | izquierda k r => exact lado e (p _ (Or.inl ⟨_,k,rfl⟩)) ⟨_,k,Or.inl rfl⟩ r
  | completa k d r => exact lado e (p _ (Or.inr ⟨_,k,d,rfl⟩)) ⟨_,k,Or.inr rfl⟩ r
  | @inicial n s k r =>
    by_cases d : D n
    · obtain ⟨a,c,m,g,_⟩ := u n d k
      have h := (InicioArcoY.inicial g (fuente g).1).mp r
      have j := (InicioArcoY.inicial g (fuente g).1).mp (e _ (by omega))
      have o := (cota (by omega : 0<81*n+20) (Classical.choose_spec r.1)).1
      rw [fija e o r.2,h,j]
    exact lado e (p _ (Or.inr ⟨_,k,d,rfl⟩)) ⟨_,k,Or.inr rfl⟩ ⟨0,Nat.zero_le _,r⟩
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem destino (e : Selector f) (m : Nat) : Hoja (81*m+20) (f (54*m+13)) := by
  have r := FechasTerminales.impar (by omega : (54*m+13)%2=1)
  rw [show T (54*m+13)=81*m+20 by unfold T;split <;> omega] at r
  exact FechasTerminales.paso r (e _ (by omega))

theorem localiza (g : Giro a c n m) (e : Selector f)
    (u : ∀ n, D n → n<L → Corta L H n) (k : m<L)
    (h : ¬Hacia L H f (SustituirY.marca c n) (f (54*m+13))) :
    Recorte L H D (SustituirY.marca c n) (81*m+20) ↔
      Vecino L H D (SustituirY.marca c n) (f (54*m+13)) := by
  have r : Recorte L H D (81*m+20) (f (54*m+13)) := .inicial k (destino e m)
  constructor
  · intro z
    apply Classical.byContradiction
    intro p
    have w := uniforme e u (fun _ => constante g p) (.unir z r)
    have y := (fuente g).2
    have t := destino e m
    have b := (cota (by omega : 0<81*m+20) (Classical.choose_spec t.1)).1
    rw [fija e y.1 y.2.1,fija e b t.2] at w
    exact h (w.mp .fin)
  rintro ⟨x,q,i,j⟩
  exact .unir (.vuelta (camino q i)) (.unir (camino q j) (.vuelta r))

theorem enlace (g : Giro a c n m) (k : n<L) (h : a+3≤H) (f : Nat → Nat) :
    Flecha L H f (SustituirY.marca c n) (f (54*m+13)) := by
  obtain ⟨x,_,v,q⟩ := InicioArcoY.preparar g
  have r := RelojFuente.fecha q (Nat.le_refl _)
  rw [Nat.sub_self] at r
  have t : iterar 2 (81*n+20)=x := by
    change T (T _)=_
    unfold T;split <;> split <;> omega
  refine ⟨3*m,⟨81*n+20,a+3,⟨n,k,Or.inr rfl⟩,h,?_⟩,
    (fuente g).1,by rw [show 18*(3*m)+13=54*m+13 by omega]⟩
  rw [show a+3=2+(a+1) by omega,sumar,t]
  exact RelojFuente.alcanza r

open Copa ParesTerminales

theorem baja (e : Selector f) (r : Hacia L H f s t) (h : Llega t) :
    Llega s ∧ E s≤E t := by
  induction r with
  | fin => exact ⟨h,Nat.le_refl _⟩
  | paso v _ ih =>
    obtain ⟨k,_,p,rfl⟩ := v
    obtain ⟨w,g⟩ := disminuye h p (e _ (by omega))
    obtain ⟨x,z⟩ := ih w
    exact ⟨x,Nat.le_trans z (Nat.le_of_lt g)⟩

theorem separa (g : Giro a c n m) (e : Selector f)
    (r : Llega (SustituirY.marca c n)) :
    ¬Hacia L H f (SustituirY.marca c n) (f (54*m+13)) := by
  intro w
  have p := disminuye r (fuente g).1 (e _ (by omega))
  rw [show 18*(3*m)+13=54*m+13 by omega] at p
  exact Nat.not_le_of_gt p.2 (CorteLocalY.baja e w p.1).2

end CorteLocalY
#print axioms CorteLocalY.estable
#print axioms CorteLocalY.uniforme
#print axioms CorteLocalY.localiza
#print axioms CorteLocalY.enlace
#print axioms CorteLocalY.separa
