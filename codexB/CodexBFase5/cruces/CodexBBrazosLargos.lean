import CodexBRedEnUno
import CodexBDosPotencias

/- Codex B · En todas las posiciones de una fila entran ramas
   con un sufijo de ceros tan largo como se pida. A peso fijo la
   diferencia respecto de la recta tiene cota independiente del tiempo. -/
namespace CodexBBrazosLargos
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta nulo)
open CodexBFilasEnteras (Filas todas)
open CodexBPasoTernario (unidad)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m w k x y z a b i j d L B t : ℕ}
set_option maxHeartbeats 2200000

structure Brazo (d w C x y : ℕ) : Prop where
  trazo : Trazo d w x y
  largo : 1≤d
  final : iterar (d-1) x=2*y
  inferior : 2^d*y<3^w*(x+C)

theorem alarga (h : Trazo d w x (2^(k+1)*y)) :
    Brazo (d+(k+1)) w (2^d) x y := by
  have f := junta h ((nulo (k+1)).mpr rfl)
  rw [add_zero] at f
  refine ⟨f,by omega,?_,?_⟩
  · rw [show d+(k+1)-1=d+k by omega,sumar,h.1,pow_succ,mul_assoc]
    exact ((nulo k).mpr rfl).1
  calc
    _ = 2^d*iterar d x := by rw [pow_add,mul_assoc,h.1]
    _ < 2^d*(iterar d x+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 3^w*(x+2^(d-w)) := by simpa only [h.2] using RelojPar.altos d x
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.pow_le_pow_right (by decide) (by omega)) _)

def Dispone (m L B w y : ℕ) := ∃ C H, ∀ j≥H, ∃ t>B,
    ∀ i≤L, ∀ r<m, Brazo j w C (r+m*(t+i)) y

theorem coloca (p : 0<m) (L B : ℕ) :
    ∃ W, ∀ w≥W, ∀ y, y%3≠0 → Dispone m L B w y := by
  obtain ⟨W,f⟩ := todas p L
  refine ⟨W,fun w l y v=>?_⟩
  obtain ⟨d,g⟩ := f w l
  refine ⟨2^d,d+m*B+1,fun j a=>?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+1≤j)
  rw [show d+1+k=d+(k+1) by omega]
  have t : m*B<2^(d-2*w)*(2^(k+1)*y) := by
    have e := Nat.le_mul_of_pos_right (2^(k+1)) (show 0<y by omega)
    have h := Nat.le_mul_of_pos_left (2^(k+1)*y) (by positivity : 0<2^(d-2*w))
    have q : k+1<2^(k+1) := Nat.lt_two_pow_self
    omega
  obtain ⟨t,u,z⟩ := g d le_rfl _ (unidad _ v _) B t
  exact ⟨t,u,fun i j r s=>alarga (z i j r s)⟩

end CodexBBrazosLargos
#print axioms CodexBBrazosLargos.alarga
#print axioms CodexBBrazosLargos.coloca
