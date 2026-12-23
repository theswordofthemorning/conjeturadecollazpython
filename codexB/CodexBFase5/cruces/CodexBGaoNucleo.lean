import CodexBGaoRectas
import CodexBPasoCualquiera

/- Codex B · Quitar los factores 2 y 3 de los dos pasos decide si
   hay citas de plazo fijo para parámetros arbitrariamente grandes.
   Si hay, el porcentaje de casillas que se reúnen por completo
   tiende a cien. -/
namespace CodexBGaoNucleo
open Salidas Reinicios Finset Filter Topology
open CodexBPendientesImpares CodexBCitaEnBloque CodexBPendientePorCita
open CodexBHuecosBinomiales CodexBGaoRectas
attribute [local irreducible] T iterar peso
variable {x y a b k r d e u v n L D t : ℕ}

def Casillas (x a d y b e L : ℕ) :=
  bien L (forma d x a).1 (forma d x a).2 (forma e y b).1 (forma e y b).2

def Frecuente (x A y B : ℕ) :=
  ∃ D, ∀ M, ∃ n≥M, Cita D (x+A*n) (y+B*n)

theorem toda (l : n∈Casillas x a d y b e L) (t : ℕ) :
    iterar (d+L) (x+2^d*a*(n+2^L*t))=iterar (e+L) (y+2^e*b*(n+2^L*t)) := by
  have s := (mem_filter.mp l).2
  rw [Une,←ajusta,←ajusta,forma,forma,Prod.mk.injEq] at s
  have f (d a n : ℕ) :
      2^d*a*(n+2^L*t)=2^d*a*n+2^(d+L)*(a*t) := by rw [pow_add];ring
  rw [f d,f e,←add_assoc,←add_assoc,(alzar _ _ _).1,(alzar _ _ _).1,
    ←mul_assoc (3^_),←mul_assoc (3^_),s.1,s.2]

theorem compatible (p : ¬3∣k) (q : ¬3∣r) (m l : ℕ) :
    Mismo (3^m*k) (3^l*r) ↔ k=r := by
  constructor
  · rintro ⟨a,b,h⟩
    rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add] at h
    obtain ⟨s,t⟩ := CodexBPasoCualquiera.resta q h
    have v := (CodexBPasoCualquiera.resta p h.symm).1
    rwa [show b+l-(a+m)=0 by omega,pow_zero,one_mul] at t
  rintro rfl
  exact ⟨l,m,by ring⟩

theorem criterio (p : ¬3∣k) (q : ¬3∣r) (x d u y e v : ℕ) :
    Mismo (forma d x (3^u*k)).2 (forma e y (3^v*r)).2 ↔ k=r := by
  simp only [forma,←mul_assoc,←pow_add]
  exact compatible p q _ _

theorem cerca (p : Odd k) (x u d y v e : ℕ) :
    Tendsto (fun L:ℕ=>(#(Casillas x (3^u*k) d y (3^v*k) e L):ℝ)/2^L) atTop (𝓝 1) := by
  simp only [Casillas,forma,←mul_assoc (3^_),←pow_add]
  exact base p _ _ _ _

theorem lejos (p : Odd k) (q : Odd r) (a : ¬3∣k) (b : ¬3∣r) (s : k≠r)
    (t : Cita D (x+2^d*(3^u*k)*n) (y+2^e*(3^v*r)*n)) :
    n<umbral x y D := by
  by_contra! l
  have o : Odd (3:ℕ) := by decide
  have f := alinea_bloque (o.pow.mul p) (o.pow.mul q) l (le_refl _) t
  exact s ((criterio a b x d u y e v).mp ⟨_,_,congrArg Prod.snd f⟩)

theorem muchas (p : Odd k) (x u d y v e : ℕ) :
    Frecuente x (2^d*(3^u*k)) y (2^e*(3^v*k)) := by
  obtain ⟨L,h⟩ := ((cerca p x u d y v e).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  have c : (Casillas x (3^u*k) d y (3^v*k) e L).Nonempty := by
    by_contra f
    change 0<(#(Casillas x (3^u*k) d y (3^v*k) e L):ℝ)/2^L at h
    simp [not_nonempty_iff_eq_empty.mp f] at h
  obtain ⟨n,g⟩ := c
  refine ⟨max d e+L,fun M=>⟨n+2^L*M,?_,d+L,by omega,e+L,by omega,toda g M⟩⟩
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _)

theorem clasificacion (p : Odd k) (q : Odd r) (a : ¬3∣k) (b : ¬3∣r)
    (x u d y v e : ℕ) :
    Frecuente x (2^d*(3^u*k)) y (2^e*(3^v*r)) ↔ k=r := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨_,l,t⟩ := h (umbral x y D)
    by_contra s
    exact (lejos p q a b s t).not_ge l
  rintro rfl
  exact muchas p _ _ _ _ _ _

end CodexBGaoNucleo
#print axioms CodexBGaoNucleo.toda
#print axioms CodexBGaoNucleo.compatible
#print axioms CodexBGaoNucleo.cerca
#print axioms CodexBGaoNucleo.lejos
#print axioms CodexBGaoNucleo.clasificacion

