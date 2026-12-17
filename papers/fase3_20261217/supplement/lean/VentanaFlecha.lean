/- Si la etiqueta de una flecha intermedia aparece en la órbita
   ordinaria antes de salir, sólo puede aparecer entre sus récords. -/
import TestigoIntermedio
namespace VentanaFlecha
open Salidas PrimeraMarca EsperaMarcas TiempoTecho FuenteTerminal TechoTerminal
variable {m x s t M L n k l a h i j d : Nat}

def MarcaEn (m i n : Nat) := T (T (iterar i m))=27*n+20

theorem entrada (f : Fuente l s) (p : T (T x)=27*l+20) :
    Primera L x k ↔ Primera L s k := by
  have e := (formas.mp (show Evento 0 x l from ⟨by omega,p⟩)).2
  rw [racha (valor f).1]
  rcases e with e|e
  · rw [show x=36*l+27-1 by omega]
  rw [show x=3*(36*l+27)-1 by omega,triple (by omega)]

theorem unica (u : Fecha M m a h) (p : MarcaEn m i k) (q : MarcaEn m j k)
    (e : i<h) (b : j<h) : i=j := by
  have eq (t : Nat) : iterar t (T (T m))=T (T (iterar t m)) := by
    change iterar t (iterar 2 m)=iterar 2 (iterar t m)
    rw [← sumar,Nat.add_comm,sumar]
  have v : Antes (T (T m)) (27*a+20) h := by
    intro l g w
    rw [eq] at w
    exact u.2 l g a ⟨u.1.1,w⟩
  have t : iterar h (T (T m))=27*a+20 := (eq h).trans u.1.2
  have z : iterar i (T (T m))=iterar j (T (T m)) := by
    rw [eq,eq]
    exact Eq.trans p (Eq.symm q)
  rcases Nat.lt_trichotomy i j with r|r|r
  · exact False.elim (sinVuelta t v r b z)
  · exact r
  exact False.elim (sinVuelta t v r e z.symm)

theorem posicion (u : Fecha M m a h) (p : MarcaEn m i k) (q : MarcaEn m j k)
    (e : i≤h) (b : j≤h) : i=j := by
  by_cases v : 24*k+17≤M
  · have r (t : Nat) (o : MarcaEn m t k) : t≠h := by
      rintro rfl
      have := Eq.trans (Eq.symm o) u.1.2
      have := u.1.1
      omega
    exact unica u p q (Nat.lt_of_le_of_ne e (r i p)) (Nat.lt_of_le_of_ne b (r j q))
  have r (t : Nat) (o : MarcaEn m t k) : h≤t :=
    Nat.le_of_not_lt fun w => u.2 t w k ⟨by omega,o⟩
  have := r i p
  have := r j q
  omega

theorem localiza (u : Fecha M m a h) (c : L≤M)
    (p : MarcaEn m i n) (w : L<24*n+17)
    (q : MarcaEn m j k) (v : j≤h) (o : i<j)
    (e : Primera L (iterar d m) k) (z : d<h) : i<d ∧ d≤j := by
  obtain ⟨r,g,y⟩ := e
  have t : d+r≤h := by
    apply Nat.le_of_not_gt
    intro a₁
    have h₁ := y (h-d) (by omega)
    rw [← sumar,show d+(h-d)=h by omega] at h₁
    exact h₁ a ⟨by have := u.1.1; omega,u.1.2⟩
  have r₁ : MarcaEn m (d+r) k := by unfold MarcaEn; rw [sumar]; exact g.2
  have := posicion u r₁ q t v
  refine ⟨Nat.lt_of_not_ge fun h₁ => ?_,by omega⟩
  have t₁ := y (i-d) (by omega)
  rw [← sumar,show d+(i-d)=i by omega] at t₁
  exact t₁ n ⟨w,p⟩

theorem entre (u : Fecha M m a h)
    (p : MarcaEn m i n) (w : n<k) (q : MarcaEn m j k) (v : j≤h) (o : i<j)
    (f : Fuente l s) (g : Fuente k t) (b₁ : l<k) (r : Red (24*n+16) s t)
    (e : MarcaEn m d l) (z : d<h) : i<d ∧ d<j := by
  have a₁ := DetectorTecho.directa g (by omega) r
  have a₂ := (entrada f e).mpr a₁
  have b : 24*n+17≤M := Nat.le_of_not_lt fun a => u.2 i (by omega) n ⟨a,p⟩
  obtain ⟨a₃,a₄⟩ := localiza u (by omega : 24*n+16≤M) p (by omega) q v o a₂ z
  refine ⟨a₃,Nat.lt_of_le_of_ne a₄ ?_⟩
  intro d₁
  subst d
  have a₅ := Eq.trans (Eq.symm e) q
  omega

end VentanaFlecha
#print axioms VentanaFlecha.entrada
#print axioms VentanaFlecha.unica
#print axioms VentanaFlecha.posicion
#print axioms VentanaFlecha.localiza
#print axioms VentanaFlecha.entre
