import CodexBAvocetasCambioDeExponente

/- Codex B · R723 · Avocetas. Un testigo de peso alto equivale a infinitos pesos, y a un testigo dentro de una banda finita calculada antes de la búsqueda. -/
namespace CodexBAvocetasCicloDelDesfase
open CodexBAvocetasRestosDeUnaRecta (comienzo)
open CodexBAvocetasLaRectaDelEncuentro (modulo rango)
open CodexBAvocetasCambioDeExponente (Admisible cambia)
open CodexBAvocetasRuedaDelPeso (rueda vueltas recorta)

def Uno (n C M p q : ℕ) :=
  ∃ w≥comienzo n M, ∃ y, Admisible n C M p q w y
def Banda (n C M p q : ℕ) :=
  ∃ w≥comienzo n M, w<comienzo n M+3^n ∧ ∃ y, Admisible n C M p q w y
def Altos (n C M p q : ℕ) :=
  ∀ H, ∃ w≥H, ∃ y, Admisible n C M p q w y

variable {n C M p q w y : ℕ}

theorem prolonga (l : 0<n) (b : 3∣C) (f : comienzo n M≤w)
    (t : Admisible n C M p q w y) :
    ∃ e, 0<e ∧ e≤3^n ∧ ∀ k, ∃ z, Admisible n C M p q (w+e*k) z := by
  obtain ⟨u,v⟩ := rango l (y+C*3^w*p)
  obtain ⟨e,r⟩ := rueda u v
  have a : n≤w := by unfold comienzo at f;omega
  exact ⟨e,r.1,r.2.1.trans v,fun k=>cambia l b t f (by omega) (vueltas r a k)⟩

theorem equivalencia (l : 0<n) (b : 3∣C) (M p q : ℕ) :
    Uno n C M p q ↔ Altos n C M p q := by
  constructor
  · rintro ⟨w,f,y,t⟩ H
    obtain ⟨e,a,_,g⟩ := prolonga l b f t
    exact ⟨w+e*H,(Nat.le_mul_of_pos_left H a).trans (Nat.le_add_left ..),g H⟩
  exact fun u=>u (comienzo n M)

theorem finita (l : 0<n) (b : 3∣C) (M p q : ℕ) :
    Uno n C M p q ↔ Banda n C M p q := by
  constructor
  · rintro ⟨w,f,y,t⟩
    obtain ⟨u,v⟩ := rango l (y+C*3^w*p)
    obtain ⟨s,a,h,r⟩ := recorta (b:=comienzo n M) u v (Nat.le_add_right n _) f
    exact ⟨s,a,by omega,cambia l b t f a r⟩
  rintro ⟨w,h,_,t⟩
  exact ⟨w,h,t⟩

end CodexBAvocetasCicloDelDesfase
#print axioms CodexBAvocetasCicloDelDesfase.prolonga
#print axioms CodexBAvocetasCicloDelDesfase.equivalencia
#print axioms CodexBAvocetasCicloDelDesfase.finita
