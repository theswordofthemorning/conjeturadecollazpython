import DosEnBanda

/-!
  El factor 2^(e−4) paga las dos marcas de entrada y deja margen
  para una marca en el extremo inferior.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime
open CollatzLocal.Fold Gate Ceiling

theorem aumenta (hx : 0<x) (hi : 3 ≤ i) (he : 3*y+1=2^i*x) : x<y := by
  have hh := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) hi)
  omega

theorem recibe (hx : Odd x) (hi : 3 ≤ i) (hj : 3≤j)
    (ho : Odd y) (hu : Odd z) (hy : 3*y+1=2^i*x) (hz : 3*z+1=2^j*y) :
    Trace x z 2 (i+j) ∧ Sobre x z x 2 := by
  have h1 : Trace x y 1 i := by
    simpa only [zero_add] using (Trace.refl hx.pos).letter (by omega : 1 ≤ i) ho hy
  have h2 : Trace y z 1 j := by
    simpa only [zero_add] using (Trace.refl ho.pos).letter (by omega : 1≤j) hu hz
  have h3 : Trace x z 2 (i+j) := h1.trans h2
  refine ⟨h3,h3.accel hx hu,?_⟩
  intro k hk
  have hxy := aumenta hx.pos hi hy
  interval_cases k
  · exact hxy.trans (aumenta ho.pos hj hz)
  rw [h2.accel ho hu]
  exact hxy

theorem posicion (hx : 0<x) (hi : 3 ≤ i)
    (he : 11 ≤ i+j) (h1 : 2^(i+j)*x < 9*N) (h2 : 9*N≤2*(2^(i+j)*x))
    (hy : 3*y+1=2^i*x) (hz : 3*z+1=2^j*y) :
    N<3*z ∧ z<N ∧ 2^(i+j-4)*x≤z := by
  have hh : 2^(i+j)*x=9*z+3+2^j := by
    rw [Nat.add_comm i,pow_add,mul_assoc,←hy,mul_add,mul_one,mul_left_comm,←hz];ring
  have hd : 8*2^j ≤ 2^(i+j)*x := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hx)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hi)
  have hv : 2048≤2^(i+j)*x :=
    (Nat.pow_le_pow_right (by decide : 0<2) he).trans (Nat.le_mul_of_pos_right _ hx)
  have ht : 16*(2^(i+j-4)*x)=2^(i+j)*x := by
    rw [show 16=(2:ℕ)^4 by decide,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : 4 ≤ i+j)]
  omega

theorem poner (hx : Odd x) (hu : ¬3 ∣ x) (hn : 256*x≤N) :
    ∃ z, N<3*z ∧ z<N ∧ Odd z ∧ Sobre x z x 2 ∧
      ∃ e≥11, Trace x z 2 e ∧ 2^(e-4)*x≤z := by
  obtain ⟨e,he,h1,h2⟩ := elige hx.pos hn
  obtain ⟨i,j,hi,hj,rfl,hw⟩ := pareja hu he
  obtain ⟨y,z,hy,hz,ho,ho'⟩ := intermedio hi hj hw
  obtain ⟨hf,hg,hl⟩ := posicion hx.pos hi he h1 h2 hy hz
  obtain ⟨ht,hs⟩ := recibe hx hi hj ho ho' hy hz
  exact ⟨z,hf,hg,ho',hs,_,he,ht,hl⟩

#print axioms aumenta
#print axioms recibe
#print axioms posicion
#print axioms poner
end
end Rapidez
