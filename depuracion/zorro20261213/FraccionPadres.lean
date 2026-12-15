/- Comprobar qué coste de recuperación basta para las visitas ya certificadas. -/
import FraccionEnPie
import CertificaEnlacePrevio
namespace RamaImpar.EnlacePrevio
open Salidas Reinicios Fraccion
set_option maxHeartbeats 5000000
attribute [local irreducible] peso iterar T

def cabe22 (f : Fila) : Bool :=
  decide (16≤f.H ∧ f.n < 9*2^f.H ∧
    2^(f.H+(38-f.H))*3^peso 16 f.r≤2^16*3^(peso f.H f.n+(38-f.H)))

theorem porFila {f : Fila} (v : vale f=true) (c : cabe22 f=true) (L : Nat) (l : 9≤L) :
    vivas 16 (peso 16 f.r) L ≤ 2^22*enlazadas f.r 16 L := by
  obtain ⟨r,p,b,h,x,w,o,e⟩ := of_decide_eq_true v
  obtain ⟨a,y,z⟩ := of_decide_eq_true c
  obtain ⟨d,u⟩ := Nat.exists_eq_add_of_le a
  let i := f.n/589824
  have n : f.r+9*2^16*i=f.n := by
    change f.r+589824*(f.n/589824)=f.n
    rw [←r,Nat.mod_add_div]
  have m : i<2^d := by
    rw [u,Nat.pow_add,←Nat.mul_assoc] at y
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm]; exact y)
  have s : ∀ j, j≤d → 2^(16+j)≤3^peso (16+j) (f.r+9*2^16*i) := by
    intro j q
    rw [n]
    have t := (Vigentes.lee e (16+j) (by omega) (by omega)).1
    rw [Nat.mul_one,Nat.mul_one] at t
    omega
  have g : Directa (f.r+9*2^16*i) (16+d) := by
    rw [n,←u]
    exact daDirecta ⟨f.m,f.j,p,b,x,w,o⟩
  have j : 2^(16+d+(38-f.H))*3^peso 16 f.r≤
      2^16*3^(peso (16+d) (f.r+9*2^16*i)+(38-f.H)) := by rw [n,←u]; exact z
  have A := fraccion m (by rw [n]; omega) s g j (L-d)
  rw [show L-d+d=L by omega, show d+(38-f.H)=22 by omega] at A
  exact A

set_option maxRecDepth 64000 in
set_option maxHeartbeats 260000000 in
theorem recuperan : filas.all cabe22=true := by decide +kernel

theorem proporcion {r : Nat} (p : r∈QuinceMenos.pendientes) (L : Nat) (l : 9≤L) :
    vivas 16 (peso 16 r) L ≤ 2^22*enlazadas r 16 L := by
  rw [←lista] at p
  obtain ⟨f,v,u⟩ := List.mem_map.mp p
  rw [←u]
  exact porFila (List.all_eq_true.mp prueba f v) (List.all_eq_true.mp recuperan f v) L l

#print axioms recuperan
#print axioms proporcion
end RamaImpar.EnlacePrevio
