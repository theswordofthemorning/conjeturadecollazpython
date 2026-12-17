/- La primera visita a 20 módulo 27 contando desde la fecha dos
   ya tiene su terminal entre las hojas de la fecha cero. -/
import DiccionarioFuente
namespace VisitaFuente
open Salidas TerminalesHuella FuenteTerminal SalidaTerminal
variable {a b x s t n m i j : Nat}

def Primera (x n i : Nat) :=
  Previa n (iterar i x) ∧ ∀ j, j<i → ∀ m, ¬Previa m (iterar j x)

theorem unica (p : Primera x n i) (q : Primera x m j) : n=m ∧ i=j := by
  have r : i=j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact False.elim (q.2 i h _ p.1)
    · exact h
    exact False.elim (p.2 j h _ q.1)
  subst j
  have u := (dos.mp p.1).symm.trans (dos.mp q.1)
  unfold Z at u
  exact ⟨by omega,rfl⟩

theorem once (n : Nat) : Primera (16*n+11) n 2 := by
  have e : T (16*n+11)=24*n+17 := Salidas.paso _ (by omega)
  constructor
  · change Previa n (T (T (16*n+11)))
    rw [e]
    exact Or.inl (Salidas.paso _ (by omega))
  rintro (_|_|j) h m q
  · have u : (16*n+11)%2=0 := par q
    omega
  · have u : T (16*n+11)%2=0 := par q
    omega
  omega

theorem veintitres (n : Nat) : Primera (32*n+23) n 3 := by
  have e : T (32*n+23)=48*n+35 := Salidas.paso _ (by omega)
  have f : T (48*n+35)=72*n+53 := Salidas.paso _ (by omega)
  constructor
  · change Previa n (T (T (T (32*n+23))))
    rw [e,f]
    exact Or.inr (Salidas.paso _ (by omega))
  rintro (_|_|_|j) h m q
  · have u : (32*n+23)%2=0 := par q
    omega
  · have u : T (32*n+23)%2=0 := par q
    omega
  · have u : T (T (32*n+23))%2=0 := par q
    rw [e,f] at u
    omega
  omega

theorem tres {k : Nat} (p : Primera (16*k+3) n i) (f : Fuente n s)
    (ih : ∀ j, j<i → ∀ b, 0<b → Primera b n j → Hoja b s) :
    Hoja (16*k+3) s := by
  have e : T (16*k+3)=24*k+5 := Salidas.paso _ (by omega)
  have e2 : T (24*k+5)=36*k+8 := Salidas.paso _ (by omega)
  have e3 : T (36*k+8)=18*k+4 := Salidas.paso _ (by omega)
  have e4 : T (18*k+4)=T (6*k+1) := by unfold T; split <;> split <;> omega
  have h := p.1
  match i with
  | 0 =>
    have u : (16*k+3)%2=0 := par h
    omega
  | 1 =>
    have u : T (16*k+3)%2=0 := par h
    omega
  | 2 =>
    change Previa n (T (T (16*k+3))) at h
    rw [e,e2] at h
    unfold Previa at h
    rw [show 16*k+3=2*(24*n+17)+1 by omega]
    exact FechasTerminales.paso (RelojFuente.vertical n) (FechasTerminales.paso (ramaR n) f)
  | l+3 =>
    have eq : ∀ j, iterar (j+4) (16*k+3)=iterar (j+1) (6*k+1) := by
      intro j
      rw [abrir,abrir,abrir,abrir,abrir,e,e2,e3,e4]
    cases l with
    | zero =>
      change Previa n (T (T (T (16*k+3)))) at h
      rw [e,e2,e3] at h
      unfold Previa at h
      omega
    | succ l =>
      have q : Primera (6*k+1) n (l+1) := by
        constructor
        · rw [← eq]; exact p.1
        rintro (_|j) r m u
        · have w : (6*k+1)%2=0 := par u
          omega
        rw [← eq] at u
        exact p.2 (j+4) (by omega) _ u
      exact FechasTerminales.paso (FechasTerminales.deTres k)
        (FechasTerminales.dobleD (by omega) (by omega) (ih _ (by omega) _ (by omega) q))

theorem primera (g : 0<x) (p : Primera x n i) (f : Fuente n s) : Hoja x s := by
  induction i using Nat.strongRecOn generalizing x with
  | ind i ih =>
    cases i with
    | zero => exact recupera f p.1
    | succ i =>
      have q : Primera (T x) n i := by
        constructor
        · rw [← abrir]; exact p.1
        intro j h m
        rw [← abrir]
        exact p.2 _ (by omega) m
      have v := ih _ (Nat.lt_succ_self _) (positivo g 1) q
      apply Classical.byContradiction
      intro h
      obtain ⟨m,r⟩ := SalidaTerminal.existe g ⟨s,v,h⟩
      apply h
      cases r with
      | once m =>
        have u := (unica p (once m)).1
        subst m
        exact f
      | veintitres m =>
        have u := (unica p (veintitres m)).1
        subst m
        exact FechasTerminales.paso (SalidaTerminal.mitad _) f
      | tres => exact tres p f ih

end VisitaFuente
#print axioms VisitaFuente.tres
#print axioms VisitaFuente.primera
