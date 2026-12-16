/- Comprobador de las desigualdades locales del reloj con seis bits.
   Cada tarifa y valor de W está en unidades de 1/4096. -/
import PlazoQuinto
namespace RelojSeis
set_option maxHeartbeats 1200000

def celda (v j : Nat) := (v >>> (17*j)) % 131072
def W (m : Nat → Nat) (i a : Nat) := celda (m (i%32)) (a%64)
def total (v : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total v j + celda v j

def Control (v : Nat) (m : Nat → Nat) (i a : Nat) : Prop :=
  if a%2=1 then
    4*4096+3*W m (i+1) ((3*a+1)/2)+W m (i+31) ((a+128-3^((i+31)%32)%128)/2) ≤
      4*(W m i a+celda v i)
  else if i=0 ∧ a%64=0 then
    ∀ r : Fin 32, W m i (2*r.val+1)+8*4096 ≤ W m i a
  else
    2*4096+W m i (a/2)+W m i ((3*a+1+128-3^i%128)/2) ≤ 2*W m i a

instance (v : Nat) (m : Nat → Nat) (i a : Nat) : Decidable (Control v m i a) := by
  unfold Control; infer_instance

def Fila (v : Nat) (m : Nat → Nat) (i : Nat) :=
  0<celda v i ∧ ∀ a : Fin 128, Control v m i a.val

instance (v : Nat) (m : Nat → Nat) (i : Nat) : Decidable (Fila v m i) := by
  unfold Fila; infer_instance

def Todas (v : Nat) (m : Nat → Nat) := ∀ i, i<32 → Fila v m i

theorem periodo (i : Nat) : 3^i%128=3^(i%32)%128 := by
  have h : ∀ j, (3^32)^j%128=1 := by
    intro j
    rw [Nat.pow_mod]
    simp
  conv => lhs; arg 1; arg 2; rw [←Nat.mod_add_div i 32]
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod]

theorem duracion :
    2*317489*205*1000 < 994*131072*1000 := by decide

theorem probabilidad : (3:Nat)^200<2^317 := by decide +kernel

theorem margen {m h M : Nat} (a : 1000*m≥409*h) (b : 1000*M≤205*h) :
    1000*317*(m+M)≤400000*m+78*400*h := by omega

#print axioms periodo
#print axioms duracion
#print axioms probabilidad
#print axioms margen
end RelojSeis
