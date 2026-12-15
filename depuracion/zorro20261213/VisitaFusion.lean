/- Una visita de un paso en el tramo hacia la fusión equilibrada. -/
import AlturaVecinas

namespace AlturaVecinas.Visita
open Salidas Reinicios
set_option maxHeartbeats 3000000

def Cotas (n M x y p q : Nat) : Prop :=
  (p=q → y=x+1 → 4*x+4≤M ∧ (x<2*n ∨ x%3=1)) ∧
  (p=q → y=x+2 → 2*x+4≤M ∧ (x<4*n ∨ x%3=2)) ∧
  (p=q → y=x+4 → x<8*n) ∧
  (p=q+1 → x+1=3*y → 2*x+4≤M) ∧
  (p=q+1 → x+2=3*y → x+4≤M)

theorem acotar {n M x y p q u v a b : Nat}
    (hm : 8*n+4≤M) (ht : M<16*n)
    (hx : x≤M) (hy : y≤M)
    (i : Paso x u a) (d : Paso y v b)
    (o : Orden n x y p q) (r : Cotas n M x y p q) :
    Cotas n M u v (p+a) (q+b) := by
  have iz : p=q+1 → x%3 ≠ 0 ∧ x<3*y := by
    intro eq
    cases o with
    | izq k e h un =>
      have hk : k=0 := by omega
      subst k
      exact ⟨un,h⟩
    | _ => omega
  have iz2 : p=q+2 → x<9*y := by
    intro eq
    cases o with
    | izq k e h _ =>
      have hk : k=1 := by omega
      subst k
      omega
    | _ => omega
  have de : q=p+1 → y%3 ≠ 0 := by
    intro eq
    cases o with
    | uno _ h => exact h.2.1
    | _ => omega
  unfold Cotas at *
  rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro e f <;> omega

theorem mantener {n x y p q u v a b : Nat}
    (hn : n > 0) (hu : n ≤ u) (hy : y < 16*n+10) (hv : v < 16*n+10)
    (corto : p=q → y=x+1 → a=0 → x<2*n)
    (i : Paso x u a) (d : Paso y v b)
    (h : Orden n x y p q) : Orden n u v (p+a) (q+b) := by
  by_cases par : a=0
  · exact derecha hn hu hy hv (fun e f => corto e f par) i d h
  by_cases igual : p=q
  · cases h with
    | piso eq k =>
      unfold Piso at k
      rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩
      · omega
      · omega
      · apply Orden.izq 0 (by omega) <;> omega
      · apply Orden.piso (by omega)
        unfold Piso
        omega
    | _ => omega
  exact derecha hn hu hy hv (fun e => (igual e).elim) i d h


def Marco (n M h : Nat) :=
  ∀ i≤h, n≤iterar i n ∧ iterar i n≤M ∧ iterar i (n+1)≤M

def ParAlto (n i : Nat) :=
  peso i n = peso i (n+1) ∧ iterar i (n+1) = iterar i n + 1 ∧
  iterar i n % 2 = 0 ∧ 2*n ≤ iterar i n

theorem hastaPar {n M j : Nat}
    (hn : 0<n) (hm : 8*n+4≤M) (ht : M<16*n) (c : Marco n M j)
    (neg : ∀ i<j, ¬ParAlto n i) :
    Orden n (iterar j n) (iterar j (n+1)) (peso j n) (peso j (n+1)) ∧
    Cotas n M (iterar j n) (iterar j (n+1)) (peso j n) (peso j (n+1)) := by
  induction j with
  | zero =>
    simp only [iterar,peso]
    refine ⟨Orden.piso rfl ?_,?_⟩
    · unfold Piso
      omega
    · unfold Cotas
      omega
  | succ j ih =>
    have ant := ih (fun i h => c i (by omega)) (fun i h => neg i (by omega))
    have corto : peso j n = peso j (n+1) →
        iterar j (n+1) = iterar j n+1 → iterar j n%2=0 → iterar j n<2*n := by
      intro e g a
      exact Nat.lt_of_not_ge (fun b => neg j (by omega) ⟨e,g,a,b⟩)
    have b := c j (by omega)
    have u := c (j+1) (by omega)
    rw [(ultimo j n).1, (ultimo j (n+1)).1] at u
    rw [(ultimo j n).1, (ultimo j (n+1)).1, (ultimo j n).2, (ultimo j (n+1)).2]
    exact ⟨mantener hn u.1 (by omega) (by omega) corto (marcha _) (marcha _) ant.1,
      acotar hm ht b.2.1 b.2.2 (marcha _) (marcha _) ant.1 ant.2⟩

private theorem menor {P : Nat → Prop} (e : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i≤j := by
  obtain ⟨i,h⟩ := e
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : ∃ j, j<i ∧ P j
    · obtain ⟨j,b,u⟩ := a
      exact ih j b u
    exact ⟨i,h,fun j b => Nat.le_of_not_gt (fun v => a ⟨j,v,b⟩)⟩

theorem primero {n M h : Nat} (hn : 0<n) (f : Fusion n h)
    (c : Marco n M h) (ht : M<16*n) :
    ∃ i, 0<i ∧ i+1<h ∧ ParAlto n i ∧ iterar i n%3=1 ∧ 4*iterar i n+4≤M := by
  have hm : 8*n+4≤M := by
    obtain ⟨i,hi,b⟩ := ocho hn f (fun j e => (c j e).1)
    have := c i hi
    omega
  have existe : ∃ i, i<h ∧ ParAlto n i := by
    apply Classical.byContradiction
    intro d
    have o := (hastaPar hn hm ht c (fun i v p => d ⟨i,v,p⟩)).1
    unfold Fusion at f
    cases o with
    | piso _ h => unfold Piso at h; omega
    | _ => omega
  obtain ⟨i,b,e⟩ := menor existe
  have bi := b.1
  have r := (hastaPar hn hm ht (j:=i) (fun j r => c j (by omega))
    (fun j r a => by have := e j ⟨by omega,a⟩; omega)).2
  have u := b.2
  have w := r.1 u.1 u.2.1
  have g : 0<i := by
    by_cases a : i=0
    · subst i
      have := u.2.2.2
      simp only [iterar] at this
      omega
    omega
  have l : i+1<h := by
    by_cases a : h=i+1
    · subst h
      have := f.1
      rw [(ultimo i n).2,(ultimo i (n+1)).2] at this
      unfold ParAlto at u
      omega
    omega
  exact ⟨i,g,l,u,w.2.resolve_left (by have := u.2.2.2; omega),w.1⟩

theorem visita {n M h : Nat} (hn : 1<n) (f : Fusion n h)
    (c : Marco n M h) (ht : M<12*n+8) :
    ∃ i m, 0<i ∧ i+1<h ∧ ParAlto n i ∧ 0<m ∧ m<n ∧
      3*m+1=iterar i n ∧ T m=iterar (i+1) n ∧ 12*m+8≤M := by
  obtain ⟨i,g,l,u,w,v⟩ := primero (by omega) f c (by omega)
  refine ⟨i,iterar i n/3,g,l,u,?_,?_,?_,?_,?_⟩
  all_goals have := u.2.2
  · omega
  · omega
  · omega
  · rw [(ultimo i n).1]
    unfold T
    split <;> split <;> omega
  · omega

#print axioms acotar
#print axioms primero
#print axioms visita
end AlturaVecinas.Visita
