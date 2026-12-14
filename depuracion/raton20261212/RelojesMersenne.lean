/- Sincronía forzada en el comienzo de dos órbitas de 3^b−1. -/
import BarreraMersenne
namespace PruebaM
open Salidas TresUnos

theorem menor_imposible {b c i j : Nat} (hi : i<j) (hb : j≤b) (hc : j≤c)
    (he : iterar i (Z b)=iterar j (Z c)) : False := by
  obtain ⟨q,e,ha,hl,_,_,hq⟩ := afine b i
  obtain ⟨p,f,hg,hh,_,_,hp⟩ := afine c j
  let w := j-i
  have hw : 0<w := by unfold w; omega
  have hj : w+i=j := by unfold w; omega
  have eq : 2^w*3^q + (2^w*e+1) = 3^p + (f+2^w) := by
    rw [he] at ha
    have ht := congrArg (2^w * ·) ha
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add,hj,Nat.mul_add] at ht
    omega
  have low : 2^w*e+1<3^j := by
    have hs := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) w) hl
    rw [Nat.mul_add,←Nat.pow_add,←Nat.pow_add,hj] at hs
    have ha' := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<j by omega)
    omega
  have high : f+2^w≤3^j := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show w≤j by omega)
    omega
  have aux (m u v : Nat) (hv : m ∣ u) : (u+v)%m=v%m := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,Nat.zero_add,Nat.mod_mod]
  have h1 : 3^j ∣ 2^w*3^q := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  have h2 : 3^j ∣ 3^p := Nat.pow_dvd_pow _ (by omega)
  have ht := congrArg (· % 3^j) eq
  rw [aux _ _ _ h1,aux _ _ _ h2,Nat.mod_eq_of_lt low] at ht
  by_cases h : f+2^w=3^j
  · rw [h,Nat.mod_self] at ht
    omega
  rw [Nat.mod_eq_of_lt (by omega : f+2^w<3^j)] at ht
  have hv : 2^w*3^q=3^p := by omega
  have h0 : 2 ∣ 3^p := hv ▸ Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 hw : 2 ∣ 2^w) (3^q)
  have hh' : 3^p%2=1 := by rw [Nat.pow_mod]; simp
  omega

theorem sincronia {b c i j : Nat} (hb : j≤b) (hc : j≤c) (hb' : i≤b) (hc' : i≤c)
    (he : iterar i (Z b)=iterar j (Z c)) : i=j := by
  rcases (show i<j ∨ i=j ∨ j<i by omega) with h|h|h
  · exact False.elim (menor_imposible h hb hc he)
  · exact h
  exact False.elim (menor_imposible h hc' hb' he.symm)

def Corto (b c l : Nat) := ∃ i j, i≤l ∧ j≤l ∧ iterar i (Z b)=iterar j (Z c)

theorem reloj {b c l : Nat} (hb : l≤b) (hc : l≤c) :
    Corto b c l ↔ iterar l (Z b)=iterar l (Z c) := by
  refine ⟨?_, fun h => ⟨l,l,Nat.le_refl _,Nat.le_refl _,h⟩⟩
  rintro ⟨i,j,hi,hj,he⟩
  have hs := sincronia (by omega) (by omega) (by omega) (by omega) he
  subst j
  rw [show l=i+(l-i) by omega,sumar,sumar i (l-i) (Z c),he]

#print axioms sincronia
#print axioms reloj

def tramo (a : Nat) := 81*a+80
def prueba (a : Nat) :=
  iterar 14 a < 3^19 ∧ iterar 14 (tramo a) < 3^19 ∧
    ((peso 14 a=peso 14 (tramo a)+4 ∧ iterar 14 a=iterar 14 (tramo a)) ↔
      a=9944 ∨ a=10416)
instance (a : Nat) : Decidable (prueba a) := by unfold prueba; infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000

theorem tabla : ∀ n : Fin 2048, prueba (8*n.val) := by decide +kernel

#print axioms tabla
end PruebaM
