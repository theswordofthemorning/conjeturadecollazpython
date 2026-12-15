/- Firmas en el corte 29. i=6 representa la altura central de la salida
   inicial, i=5 la altura triple, i=7 la altura dividida por 3. -/
import RigidezVecino
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def resto29 (i : Nat) := 331922675*178956971^i % 2^29
def aditivo29 (x : Nat) := 2^29*(iterar 29 x+1)-3^(peso 29 x)*(x+1)
def fuera29 (i v A : Nat) : Prop :=
  i=5 ∨ i=6 ∨ v<i ∨
  A+2^29*2^(v-i)≤3^(v-i)*1815560973 ∨
  (i<v ∧ A=3^(v-i)*1815560973)

instance (i v A : Nat) : Decidable (fuera29 i v A) := by unfold fuera29; infer_instance

def fila29 (i : Nat) : Bool :=
  let r := resto29 i
  r != 0 && decide (fuera29 i (peso 29 (r-1)) (aditivo29 (r-1)))

theorem filas29 : (List.range 30).all fila29=true := by decide +kernel

theorem sitio29 : peso 29 474728106=6 ∧ aditivo29 474728106=1815560973 := by decide +kernel

attribute [local irreducible] iterar peso T

theorem dato29 (x : Nat) :
    2^29*(iterar 29 x+1)=3^(peso 29 x)*(x+1)+aditivo29 x := by
  unfold aditivo29
  have := (errorAumentado 29 x).1
  omega

theorem conserva29 {x r : Nat} (m : (x+1)%2^29=r) (a : 0<r) :
    peso 29 x=peso 29 (r-1) ∧ aditivo29 x=aditivo29 (r-1) := by
  let t := (x+1)/2^29
  have e : x=r-1+2^29*t := by unfold t; omega
  have y := alzar 29 (r-1) t
  rw [← e] at y
  refine ⟨y.2,?_⟩
  unfold aditivo29
  rw [y.1,y.2,show x+1=(r-1+1)+2^29*t by omega,Nat.mul_add _ (r-1+1),
      show 3^(peso 29 (r-1))*(2^29*t)=2^29*(3^(peso 29 (r-1))*t) by ac_rfl]
  omega

theorem tabla29 {i y : Nat} (m : (y+1)%2^29=resto29 i) :
    fuera29 i (peso 29 y) (aditivo29 y) := by
  by_cases a : i<30
  · have h := List.all_eq_true.mp filas29 i (List.mem_range.mpr a)
    simp only [fila29,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    have b := conserva29 m (by have := h.1; omega)
    rw [b.1,b.2]
    exact h.2
  · have := cantidad 29 y
    exact Or.inr (Or.inr (Or.inl (by omega)))

theorem inverso29 (i x : Nat) :
    (178956971^i*(3^i*x))%2^29=x%2^29 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ' (m:=178956971),Nat.pow_succ' (m:=3),
        show 178956971*178956971^i*(3*3^i*x)=
          (2^29+1)*(178956971^i*(3^i*x)) by
            rw [show 2^29+1=178956971*3 by decide]; ac_rfl]
    omega

theorem reducir29 {i x y : Nat} (a : (x+1)%2^29=474728107)
    (b : 3^i*(y+1)=3^6*(x+1)) : (y+1)%2^29=resto29 i := by
  rw [←inverso29 i (y+1),b, ←Nat.mul_mod_mod,show 3^6*(x+1)%2^29=331922675 by omega,
      Nat.mul_comm]
  rfl

#print axioms filas29
#print axioms sitio29
#print axioms tabla29
#print axioms reducir29
end RamaImpar
