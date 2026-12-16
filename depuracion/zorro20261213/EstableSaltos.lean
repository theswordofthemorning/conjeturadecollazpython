/- Recorrer únicamente posiciones de la familia estable x=9k+2.
   Se reserva el precio D−1 para cada primer salto que falte. -/
import TablaTres
import EsperaRama
namespace EstableSaltos
open SieteRelojes EsperaRama Salidas Copa

set_option maxHeartbeats 1600000

theorem estable (x i : Nat) (p : x%9=2) : destino x i%9=2 := by
  cases i with
  | zero => simpa [destino] using p
  | succ i => rw [siguiente]; omega

theorem compone (x i d : Nat) : destino (destino x i) d=destino x (i+d) := by
  have a := escala (destino x i) d
  rw [escala x i,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm d i,←escala x (i+d)] at a
  omega

theorem recupera {x y i : Nat} (e : destino x i=destino y i) : x=y := by
  have a := escala x i
  rw [e,escala] at a
  have p : 0<9^i := Nat.pow_pos (by decide)
  have := Nat.eq_of_mul_eq_mul_left p a
  omega

def Suma (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Suma e n + e n

theorem precio {D : Nat} {d e : Nat → Nat} {N : Nat}
    (a : ∀ i<N, d i≤D ∧ (e i=0 → d i=1)) : Coste d N≤(D-1)*Suma e N := by
  induction N with
  | zero => simp [Coste,Suma]
  | succ k ih =>
    have t := ih (fun i p => a i (by omega))
    obtain ⟨b,c⟩ := a k (by omega)
    rw [Coste,Suma,Nat.mul_add]
    by_cases h : e k=0
    · rw [c h]; omega
    have := Nat.le_mul_of_pos_right (D-1) (show 0<e k by omega)
    omega

theorem cubre {x N D : Nat} {e : Nat → Nat} (p : 0<D)
    (a : ∀ i<N, e i=0 → Junta (destino x i) (destino x (i+1)))
    (b : (D-1)*Suma e N<N)
    (c : ∀ i<N, ∃ d, 0<d ∧ d≤D ∧ Junta (destino x i) (destino (destino x i) d)) :
    Junta x (9*x+2) := by
  classical
  have v (i : Nat) : ∃ d, 0<d ∧ d≤D ∧ (e i=0 → d=1) ∧
      (i<N → Junta (destino x i) (destino x (i+d))) := by
    by_cases h : e i=0
    · exact ⟨1,by decide,p,fun _ => rfl,fun l => a i l h⟩
    by_cases u : i<N
    · obtain ⟨d,l,m,z⟩ := c i u
      rw [compone] at z
      exact ⟨d,l,m,fun w => (h w).elim,fun _ => z⟩
    exact ⟨1,by decide,p,fun _ => rfl,fun l => (u l).elim⟩
  let d := fun i => Classical.choose (v i)
  have t (i : Nat) : 0<d i ∧ d i≤D ∧ (e i=0 → d i=1) ∧
      (i<N → Junta (destino x i) (destino x (i+d i))) := Classical.choose_spec (v i)
  apply une (x:=x) (N:=N) (d:=d)
  · exact fun i l => ⟨(t i).1,Or.inr ((t i).2.2.2 l)⟩
  exact Nat.lt_of_le_of_lt (precio (fun i _ => ⟨(t i).2.1,(t i).2.2.1⟩)) b

theorem constantes :
    99^2*2*200<200^2*99 ∧ 2*495<1000 ∧ 41*16*1000>84*7616+16*1000 := by decide

#print axioms estable
#print axioms compone
#print axioms recupera
#print axioms precio
#print axioms cubre
#print axioms constantes
end EstableSaltos
