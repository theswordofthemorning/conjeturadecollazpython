/- Si hay retorno y 27M<256n+462, la visita satisface 256m+462≤27M. -/
import PasoMargen
namespace Franjas.Margen
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fuera (n x y : Nat) := x<n || 256*n+462≤27*x || 256*n+462≤27*y
def corta : Nat → Nat → Nat → Nat → Bool
  | 0,n,x,y => fuera n x y
  | k+1,n,x,y => fuera n x y || (y != x+1 && corta k n (T x) (T y))

theorem menores :
    (List.range 598).all (fun j => corta 21 (j+2) (T (j+2)) (T (j+3))) = true :=
  by decide +kernel

theorem sinRetorno {k n x y h : Nat} (c : ∀ i≤h, Caja n (iterar i x) (iterar i y))
    (v : iterar h y=iterar h x+1) (a : corta k n x y) : False := by
  induction k generalizing x y h with
  | zero =>
    have b : Caja n x y := c 0 (by omega)
    unfold Caja at b
    simp only [corta,fuera,Bool.or_eq_true,decide_eq_true_eq] at a
    omega
  | succ k ih =>
    have b : Caja n x y := c 0 (by omega)
    unfold Caja at b
    simp only [corta,fuera,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at a
    rcases a with a|⟨a,d⟩
    · omega
    cases h with
    | zero => exact a v
    | succ h => exact ih (h:=h) (fun i hi => c (i+1) (by omega)) v d


theorem inicio {n r k : Nat} (hn : 1<n) (hr : 0<r) (hk : 3*n+1<4*k)
    (c : ∀ i≤r, Caja k (iterar i n) (iterar i (n+1))) : En n 1 (Bajo k) := by
  have b : k≤T n := (c 1 hr).1
  refine ⟨3,1,?_,by decide,?_⟩
  · simp [Dibujo,Figura,iterar,peso]
    rcases marcha n with h|h <;> rcases marcha (n+1) with g|g <;> omega
  · change 3888*T n+38880<7776*k+38880
    rcases marcha n with h|h <;> omega

theorem necesaria {n r k : Nat} (hn : 1<n) (hr : 0<r) (hk : 3*n+1<4*k) (b : 500≤k)
    (c : ∀ i≤r, Caja k (iterar i n) (iterar i (n+1))) (v : En n r Vecinos) :
    ∃ i, 0<i ∧ i<r ∧ En n i (Objetivo k) := by
  apply Classical.byContradiction
  intro neg
  have recorre : ∀ j, 0<j → j≤r → En n j (Bajo k) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj h
      by_cases u : j=0
      · subst j
        exact inicio hn hr hk c
      have m := c (j+1) h
      have e : iterar (j+1) n ≠ iterar (j+1) (n+1) := by
        intro eq
        have w := congrArg (iterar (r-(j+1))) eq
        rw [← sumar,← sumar,Nat.add_sub_of_le h] at w
        have := v.2
        omega
      unfold En
      rw [(ultimo j n).1,(ultimo j (n+1)).1] at m e ⊢
      rw [(ultimo j n).2,(ultimo j (n+1)).2]
      exact conserva b (c j (by omega)) m e (ih (by omega) (by omega))
        (fun o => neg ⟨j,by omega,by omega,o⟩)
  exact excluido (c r (Nat.le_refl _)) (recorre r hr (Nat.le_refl _)) v

def MarcoHasta (n r m : Nat) :=
  ∀ i≤r, n≤iterar i n ∧ iterar i n≤m ∧ iterar i (n+1)≤m

theorem visita {n r M : Nat} (hn : 1<n) (hr : 0<r)
    (c : MarcoHasta n r M) (v : En n r Vecinos) (u : 27*M<256*n+462) :
    ∃ i m, 0<i ∧ i<r ∧ En n i Marca ∧ 0<m ∧ m<n ∧ 256*m+462≤27*M ∧
      27*m+23=16*iterar i n ∧ iterar 4 m=iterar i n := by
  have a : 600≤n := by
    apply Nat.le_of_not_lt
    intro h
    have d := List.all_eq_true.mp menores (n-2) (List.mem_range.mpr (by omega))
    rw [show n-2+2=n by omega,show n-2+3=n+1 by omega] at d
    cases r with
    | zero => omega
    | succ r =>
      apply sinRetorno (h:=r) (n:=n) _ v.2 d
      intro j hj
      have f := c (j+1) (by omega)
      rw [iterar,iterar] at f
      unfold Caja
      omega
  obtain ⟨j,hj,y⟩ := alturaVuelta hn hr v.2 v.1 (fun j e => (c j e).1)
  have w := c j hj
  let k := (27*M-462)/256+1
  have b : 500≤k := by unfold k; omega
  have d : 3*n+1<4*k := by unfold k; omega
  have e : k≤n := by unfold k; omega
  have f : 27*M<256*k+462 := by unfold k; omega
  have g : ∀ i≤r, Caja k (iterar i n) (iterar i (n+1)) := by
    intro i hi
    have := c i hi
    unfold Caja
    omega
  obtain ⟨i,hi,di,h⟩ := necesaria hn hr d b g v
  have x := h.1.2.2
  have z := h.2
  let t := iterar i n/27
  have l : iterar i n=27*t+20 := by unfold t; omega
  exact ⟨i,16*t+11,hi,di,h.1,by omega,by omega,by unfold k at z; omega,by omega,
    (cuatro t).trans l.symm⟩

#print axioms necesaria
#print axioms visita
end Franjas.Margen
