/- Cada fuente cerrada da un mínimo diferente. La separación permite
   cualquier número de pasos y cambios de sentido bajo el techo. -/
import TechoTerminal
namespace MinimosTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal
variable {M N s t x y m n : Nat}

def Minimo (M m : Nat) := 1<m ∧ m≤M ∧ ∀ y, Red M m y → m≤y

theorem limites (h : Red M x y) : 0<x ∧ x≤M ∧ 0<y ∧ y≤M := by
  induction h with
  | base g b => omega
  | baja g b r => have := menor g r; omega
  | vuelta _ ih => omega
  | unir _ _ ih ij => omega

theorem minimoDe (f : Cerrada M s) (p : Red M s x) :
    ∃ m, Red M s m ∧ Minimo M m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ y, Red M x y ∧ y<x
    · obtain ⟨y,h,b⟩ := e
      exact ih _ b (.unir p h)
    have a := limites p
    have b : x≠1 := by intro q; rw [q] at p; exact sinUno f p
    refine ⟨x,p,by omega,by omega,?_⟩
    intro y h
    exact Nat.le_of_not_lt (fun u => e ⟨y,h,u⟩)

theorem terminal (u : Minimo M m) : Terminal m := by
  obtain ⟨a,b,h⟩ := u
  intro y p
  have := menor (by omega) p
  have := h _ (.baja (by omega) b p)
  omega

theorem inyeccion (a : N≤M) :
    ∃ e : Nat → Nat, (∀ s, s≤N → Cerrada M s →
      Red M s (e s) ∧ e s≤s ∧ Minimo M (e s) ∧ Terminal (e s)) ∧
      ∀ s t, s≤N → t≤N → Cerrada M s → Cerrada M t → e s=e t → s=t := by
  have u (s : Nat) : ∃ m, s≤N → Cerrada M s →
      Red M s m ∧ m≤s ∧ Minimo M m ∧ Terminal m := by
    by_cases z : s≤N ∧ Cerrada M s
    · obtain ⟨h,f⟩ := z
      have b : 0<s := by obtain ⟨_,g,_⟩ := f; have := (valor g).2; omega
      obtain ⟨m,p,k⟩ := minimoDe f (.base b (by omega))
      exact ⟨m,fun _ _ => ⟨p,k.2.2 _ (.vuelta p),k,terminal k⟩⟩
    exact ⟨s,fun h f => False.elim (z ⟨h,f⟩)⟩
  let e (s : Nat) := Classical.choose (u s)
  have h (s : Nat) := Classical.choose_spec (u s)
  refine ⟨e,h,?_⟩
  intro s t p q f g v
  have r : Red M s (e s) := (h _ p f).1
  rw [v] at r
  exact distinta f g (.unir r (.vuelta (h _ q g).1))

theorem iterados (g : 0<x) (n : Nat) (h : ∀ i, i≤n → iterar i x≤M) :
    Red M x (iterar n x) := by
  induction n with
  | zero => exact .base g (h 0 (Nat.le_refl _))
  | succ n ih =>
    have q := h (n+1) (Nat.le_refl _)
    rw [sumar n 1] at q ⊢
    exact .unir (ih (fun i b => h i (by omega)))
      (pasoT (positivo g n) (h n (by omega)) q)

theorem excursion (a : Minimo M m) (p : iterar n m<m) :
    ∃ i, i<n ∧ M<iterar i m := by
  apply Classical.byContradiction
  intro z
  have g := a.1
  have y := a.2.1
  have q : ∀ i, i≤n → iterar i m≤M := by
    intro i h
    by_cases b : i=n
    · subst i; omega
    exact Nat.le_of_not_lt (fun k => z ⟨i,by omega,k⟩)
  have := a.2.2 _ (iterados (by omega) n q)
  omega

theorem umbral (h : Terminal s) (b : 1<s) (u : FinImpar s t) :
    Cerrada M s ↔ 3*M+3<2*t := by
  obtain ⟨n,f⟩ := corresponde (by omega) h (by omega)
  have := unico u (valor f).1
  constructor
  · rintro ⟨m,g,k⟩
    have := indice f g
    omega
  intro k
  exact ⟨n,f,by omega⟩

end MinimosTecho
#print axioms MinimosTecho.minimoDe
#print axioms MinimosTecho.terminal
#print axioms MinimosTecho.inyeccion
#print axioms MinimosTecho.excursion
#print axioms MinimosTecho.umbral
