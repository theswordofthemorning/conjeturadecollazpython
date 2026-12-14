/- Un único residuo centrado para dos palabras de pesos arbitrarios. -/
import MinimosPerfil
namespace Camaleonas
open Salidas TresUnos

def expresion (m : Nat) (z : Int) (U V : Palabra) : Int :=
  (3:Int)^(U.count true)*(3:Int)^(V.count true)*z +
    m*((3:Int)^(V.count true)*terminoAfin U-(3:Int)^(U.count true)*terminoAfin V)

def Transportable (m : Nat) (z : Int) (U V : Palabra) :=
  (2:Int)^U.length ∣ expresion m z U V

theorem identidad_variable (h x y m : Nat) (z : Int) :
    (3:Int)^((bits h x).count true)*(3:Int)^((bits h y).count true)*
      ((m:Int)*((x:Int)-y)-z) + expresion m z (bits h x) (bits h y) =
    2^h*((m:Int)*(3^((bits h y).count true)*iterar h x -
      3^((bits h x).count true)*iterar h y)) := by
  have hx := congrArg (fun n : Nat => (n:Int)) (afin_bits h x)
  have hy := congrArg (fun n : Nat => (n:Int)) (afin_bits h y)
  simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,
    show ((3:Nat):Int)=3 by rfl] at hx hy
  unfold expresion
  have h₁ := congrArg (fun i => (m:Int)*3^((bits h y).count true)*i) hx
  have h₂ := congrArg (fun i => (m:Int)*3^((bits h x).count true)*i) hy
  grind

theorem admisible_iff (h x y m : Nat) (z : Int) :
    Transportable m z (bits h x) (bits h y) ↔ (2:Int)^h ∣ (m:Int)*((x:Int)-y)-z := by
  unfold Transportable
  rw [bits_largo]
  have hh := Int.dvd_mul_right ((2:Int)^h) ((m:Int)*(3^((bits h y).count true)*iterar h x -
      3^((bits h x).count true)*iterar h y))
  rw [←identidad_variable h x y m z] at hh
  constructor
  · intro hd
    have ht := Int.natAbs_dvd_natAbs.mpr ((Int.dvd_add_left hd).mp hh)
    rw [←Int.pow_add,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at ht
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow]
    exact (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ht
  · intro hd
    exact (Int.dvd_add_right (Int.dvd_mul_of_dvd_right hd)).mp hh

def Centrado (h : Nat) (z : Int) := -((2:Int)^h)≤2*z ∧ 2*z<(2:Int)^h

def centrar (h : Nat) (w : Int) :=
  let t := w%((2:Int)^h)
  if 2*t<(2:Int)^h then t else t-(2:Int)^h

theorem datos_centro (h : Nat) (w : Int) :
    Centrado h (centrar h w) ∧ (2:Int)^h ∣ w-centrar h w := by
  have hp : 0<(2:Int)^h := Int.pow_pos (by decide)
  have ha := Int.emod_nonneg w (Int.ne_of_gt hp)
  have hb := Int.emod_lt_of_pos w hp
  have hv : (2:Int)^h ∣ w-w%(2:Int)^h := by
    refine ⟨w/(2:Int)^h,?_⟩
    rw [Int.emod_def]; omega
  unfold Centrado centrar
  dsimp only
  split
  · exact ⟨by omega,hv⟩
  refine ⟨by omega,?_⟩
  rw [show w-(w%(2:Int)^h-2^h)=w-w%(2:Int)^h+2^h by omega]
  exact Int.dvd_add hv (Int.dvd_refl _)

theorem unico_centro {h : Nat} {w z : Int} (hc : Centrado h z) (hd : (2:Int)^h ∣ w-z) :
    z=centrar h w := by
  obtain ⟨hz,hh⟩ := datos_centro h w
  have ht := Int.dvd_sub hd hh
  unfold Centrado at hc hz
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by omega)
  omega

theorem unico_variable {h x y m : Nat} {z : Int} (hc : Centrado h z) :
    Transportable m z (bits h x) (bits h y) ↔ z=centrar h (m*((x:Int)-y)) := by
  rw [admisible_iff]
  exact ⟨unico_centro hc,fun he => he.symm ▸ (datos_centro h _).2⟩

#print axioms identidad_variable
#print axioms admisible_iff
#print axioms datos_centro
#print axioms unico_variable
end Camaleonas
