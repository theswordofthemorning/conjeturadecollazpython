import CodexBMediaUniforme
import CodexBRigidezPadres

/- Codex B · Aplicación a los padres, incluidas dos colas
   del mismo padre. Criterio finito y con media para 4/3. -/
namespace CodexBMediaPadres
open Salidas Reinicios Finset CodexBFraccionCiclo CodexBReduccionClasica
open CodexBPendientePorCita CodexBMediaUniforme CodexBCitaEnBloque
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s u v x y d k a b D M L : ℕ}

theorem padres (p : r∈QuinceMenos.pendientes) (q : s∈QuinceMenos.pendientes) (u v : ℕ) :
    Media (r+589824*u) 589824 (s+589824*v) 589824 ↔ r=s ∧ u=v := by
  rw [clasico (by decide) (by decide),CodexBRigidezPadres.distintos p q]

theorem bloque_padres (p : r∈QuinceMenos.pendientes) (q : s∈QuinceMenos.pendientes)
    (h : r≠s) (l : umbral r s (16+L)≤M) (k : ℕ) :
    #(aciertos (16+L) r 589824 s 589824 M L)+L.choose k≤2^L := by
  have v : ¬Clasica r 589824 s 589824 := by
    simpa [h] using CodexBRigidezPadres.distintos p q 0 0
  rw [show 589824=2^16*9 by decide,clasica (by decide : Odd (9:ℕ)) (by decide)] at v
  rw [show 589824=2^16*9 by decide]
  exact bloque (by decide) (by decide) v l (by omega) k

theorem diez_padres (p : r∈QuinceMenos.pendientes) (q : s∈QuinceMenos.pendientes)
    (h : r≠s) (l : umbral r s 26≤M) : #(aciertos 26 r 589824 s 589824 M 10)≤772 := by
  have t := bloque_padres (L:=10) p q h l 5
  rw [show Nat.choose 10 5=252 by decide +kernel,show (2:ℕ)^10=1024 by decide] at t
  norm_num at t
  omega

theorem media_cuatro (q : Odd k) (x d : ℕ) :
    Media x (3*(2^d*k)) x (4*(2^d*k)) ↔ iterar d x=1 ∨ iterar d x=2 := by
  have : 0<k := by have := Nat.odd_iff.mp q;omega
  rw [clasico (by positivity) (by positivity)]
  exact CodexBFraccionCiclo.cuatro q x d

theorem bloque_cuatro (q : Odd k) (l : umbral x x (d+2+L)≤M) :
    2^L < #(aciertos (d+2+L) x (3*(2^d*k)) x (4*(2^d*k)) M L)+L.choose (L/2) ↔
    iterar d x=1 ∨ iterar d x=2 := by
  rw [←media_cuatro q,show 3*(2^d*k)=2^d*(3*k) by ring,
    show 4*(2^d*k)=2^(d+2)*k by rw [pow_add];ring]
  have p := (by decide : Odd (3:ℕ)).mul q
  rw [criterio p q]
  constructor
  · intro g
    by_contra v
    exact g.not_ge (bloque p q v l (by omega) _)
  intro v
  have r : aciertos (d+2+L) x (2^d*(3*k)) x (2^(d+2)*k) M L=range (2^L) := by
    ext i
    rw [mem,mem_range]
    exact and_iff_left ⟨d,by omega,d+2,by omega,CodexBFormaReducida.alinea v _⟩
  rw [r,card_range]
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

end CodexBMediaPadres
#print axioms CodexBMediaPadres.padres
#print axioms CodexBMediaPadres.bloque_padres
#print axioms CodexBMediaPadres.diez_padres
#print axioms CodexBMediaPadres.media_cuatro
#print axioms CodexBMediaPadres.bloque_cuatro

