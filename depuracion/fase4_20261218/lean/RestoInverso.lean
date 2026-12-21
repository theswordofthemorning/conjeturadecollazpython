import RutasInversas
import RamasPar

/- La lectura ternaria vuelve a empezar en 68. Un paso impar aporta
   una cifra y un paso par conserva el módulo actual. -/
namespace AlturaInversa
open Salidas Reinicios Letras Raices EnlacePar
variable {j x y : ℕ}

structure Estado where
  n : ℕ
  r : ℕ
def inicio : Estado := ⟨0,0⟩
def valido (a : Estado) (x : ℕ) := a.n ≤ K ∧ a.r=x%3^a.n
def proximo (a : Estado) (b : Bool) : Estado :=
  let n := min (a.n+b.toNat) K
  let t := 3^b.toNat*a.r+b.toNat
  ⟨n,t*((3^n+1)/2)%3^n⟩

def cambio (j : ℕ) (a : Estado) (b : Bool) :=
  if j<68 then inicio else proximo a b
def minimo (j : ℕ) (a : Estado) :=
  if j<68 then 0 else if a.n=K then exigeRuta j a.r else 0

theorem inv (j x y : ℕ) (e : y ≡ 2*x [MOD 3^j]) :
    y*((3^j+1)/2) ≡ x [MOD 3^j] := by
  have v := e.mul_right ((3^j+1)/2)
  have a : 3^j%2=1 := by simpa using Cota.impar 1 j (by decide)
  rw [mul_comm 2,mul_assoc,show 2*((3^j+1)/2)=3^j+1 by omega,mul_add,mul_one] at v
  exact v.trans (by rw [Nat.ModEq,add_comm,Nat.add_mul_mod_self_right])

theorem avanza {a : Estado} (p : valido a x) : valido (proximo a (Letras.bit x)) (T x) := by
  let b := (Letras.bit x).toNat
  have r : a.r ≡ x [MOD 3^a.n] := by rw [Nat.ModEq,p.2,Nat.mod_mod]
  have t : 3^b*x+b=2*T x := by
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [b,Letras.bit,T,e] <;> omega
  have q := (Nat.ModEq.mul_left' (3^b) r).add_right b
  rw [t,←pow_add,add_comm b a.n] at q
  exact ⟨min_le_right _ _,inv _ _ _ (q.of_dvd (pow_dvd_pow 3 (min_le_left _ _)))⟩

theorem sigue {a : Estado} (p : valido a x) : valido (cambio j a (Letras.bit x)) (T x) := by
  rw [cambio]
  split
  · simp [valido,inicio,Nat.mod_one]
  · exact avanza p

theorem necesario {a : Estado} (p : valido a (iterar j x)) (h : 1<x) (hm : Minimo x) :
    minimo j a ≤ peso j x := by
  rw [minimo]
  split
  · exact Nat.zero_le _
  · split
    · rename_i g e
      exact visita (by omega) h hm (by rw [p.2,e];rfl)
    · exact Nat.zero_le _

#print axioms avanza
#print axioms necesario
end AlturaInversa
