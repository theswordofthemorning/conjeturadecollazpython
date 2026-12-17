/- Fijados la fecha, el peso y el valor de llegada, la corrección
   menor que t deja como mucho t orígenes. -/
import BosqueEventos
namespace FibraEvento
open Salidas PalabrasExcursion UmbralAditivo
variable {x i K r y t h N n k : Nat}

def Corta (i r y t x : Nat) := cuenta i x=r ∧ iterar i x=y ∧ 2^i*y<3^r*(x+t)

theorem cerca {z : Nat} (p : Corta i r y t x) (d : Corta i r y t z) : x<z+t := by
  have a := CapasPrefijos.multiplicador i x
  rw [p.1,p.2.1] at a
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt a d.2.2)

theorem cantidad {f : Nat → Nat} (p : ∀ j, j<k → Corta i r y t (f j))
    (d : ∀ a b, a<b → b<k → f a≠f b) : k≤t := by
  by_cases e : k=0
  · omega
  obtain ⟨m,⟨a,u,g⟩,b⟩ := OctavaDoble.primero
    (P:=fun v => ∃ j, j<k ∧ f j=v) (show ∃ j, j<k ∧ f j=f 0 from ⟨0,by omega,rfl⟩)
  have menor (j : Nat) (w : j<k) : m≤f j :=
    Nat.le_of_not_lt fun l => b _ l ⟨j,w,rfl⟩
  apply Franjas.palomar (fun j => f j-m)
  · intro j w
    have := cerca (p j w) (p a u)
    have := menor j w
    omega
  intro j l v w q
  have := menor j (by omega)
  have := menor l w
  exact d j l v w (by omega)

theorem banda (v : N=2^h) (a : N≤x) (b : x<2*N) (c : i≤h)
    (g : K*N<24*n+17) (u : 24*n+17≤2*(K*N))
    (e : PrimeraMarca.Evento (24*n+16) (iterar i x) n) :
    K*2^i≤2*3^cuenta i x ∧ 3^cuenta i x≤13*K*2^i := by
  have o := (PrimeraMarca.formas.mp e).2
  have ne : 0<N := v.symm ▸ Nat.pow_pos (by decide : 0<2)
  have w : 2^i≤N := by rw [v]; exact Nat.pow_le_pow_right (by decide) c
  have l := RetornoExcursion.final i x
  have r := CapasPrefijos.multiplicador i x
  constructor
  · have l₁ := Nat.mul_le_mul_left (2^i)
      (show 3*(K*N)≤2*iterar i x by omega)
    have l₂ := Nat.mul_le_mul_left (3^cuenta i x) (show x+2^i≤3*N by omega)
    apply Nat.le_of_mul_le_mul_right _ (show 0<3*N by omega)
    rw [show K*2^i*(3*N)=2^i*(3*(K*N)) by ac_rfl,
        show 2*3^cuenta i x*(3*N)=2*(3^cuenta i x*(3*N)) by ac_rfl,
        Nat.mul_left_comm (2^i) 2] at *
    omega
  have l₁ := Nat.mul_le_mul_left (2^i) (show iterar i x≤13*(K*N) by omega)
  have l₂ := Nat.mul_le_mul_left (3^cuenta i x) a
  apply Nat.le_of_mul_le_mul_right _ ne
  rw [show 13*K*2^i*N=2^i*(13*(K*N)) by ac_rfl]
  omega

theorem pesos {s : Nat} (p : 0<K) (a : K*2^i≤2*3^r) (b : 3^s≤13*K*2^i) :
    s<r+3 := by
  apply Nat.lt_of_not_ge
  intro e
  have c := Nat.pow_le_pow_right (by decide : 0<3) e
  rw [Nat.pow_add] at c
  rw [Nat.mul_assoc] at b
  have := Nat.mul_pos p (Nat.pow_pos (n:=i) (by decide : 0<2))
  omega

end FibraEvento
#print axioms FibraEvento.cerca
#print axioms FibraEvento.cantidad
#print axioms FibraEvento.banda
#print axioms FibraEvento.pesos
