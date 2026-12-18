/- Familia de seis lados con cinco visitas en una misma trayectoria. -/
import Reinicios
namespace CuatroIntermedios
open Salidas Reinicios

def pasoBase (t : Nat) := 2^8*3^13*t
def salto (t : Nat) := 2^86*pasoBase t
def a (t : Nat) := 13879+salto t
def b (t : Nat) := 15827+3^14*2^64*pasoBase t
def c (t : Nat) := 13354+3^17*2^59*pasoBase t
def d (t : Nat) := 16043+3^26*2^45*pasoBase t
def e (t : Nat) := 14455+3^36*2^29*pasoBase t
def f (t : Nat) := 3477+9*3^51*pasoBase t
def y (i : Nat) := 81*i+20

theorem orden (t : Nat) :
    f t < c t ∧ c t < a t ∧ a t < e t ∧ e t < b t ∧ b t < d t ∧
    a t%8=7 ∧ b t%8=3 ∧ c t%8=2 ∧ d t%8=3 ∧ e t%8=7 ∧
    f t%8=5 ∧ f t%9≠2 ∧ 6*(d t+1) ≤ 6*16384+7*salto t := by
  unfold a b c d e f salto pasoBase
  omega

theorem visitas (t : Nat) :
    iterar 22 (y (a t)) = y (b t) ∧
    iterar 27 (y (a t)) = y (c t) ∧
    iterar 41 (y (a t)) = y (d t) ∧
    iterar 57 (y (a t)) = y (e t) ∧
    iterar 86 (y (a t)) = 9*f t+2 := by
  have i := (alzar 22 1124219 (81*2^64*pasoBase t)).1
  have j := (alzar 27 1124219 (81*2^59*pasoBase t)).1
  have k := (alzar 41 1124219 (81*2^45*pasoBase t)).1
  have l := (alzar 57 1124219 (81*2^29*pasoBase t)).1
  have m := (alzar 86 1124219 (81*pasoBase t)).1
  have r : iterar 22 1124219=1282007 ∧ peso 22 1124219=14 := by decide +kernel
  have s : iterar 27 1124219=1081694 ∧ peso 27 1124219=17 := by decide +kernel
  have u : iterar 41 1124219=1299503 ∧ peso 41 1124219=26 := by decide +kernel
  have v : iterar 57 1124219=1170875 ∧ peso 57 1124219=36 := by decide +kernel
  have w : iterar 86 1124219=31295 ∧ peso 86 1124219=51 := by decide +kernel
  rw [r.1,r.2,show 1124219+2^22*(81*2^64*pasoBase t)=y (a t) by unfold y a salto; omega] at i
  rw [s.1,s.2,show 1124219+2^27*(81*2^59*pasoBase t)=y (a t) by unfold y a salto; omega] at j
  rw [u.1,u.2,show 1124219+2^41*(81*2^45*pasoBase t)=y (a t) by unfold y a salto; omega] at k
  rw [v.1,v.2,show 1124219+2^57*(81*2^29*pasoBase t)=y (a t) by unfold y a salto; omega] at l
  rw [w.1,w.2,show 1124219+2^86*(81*pasoBase t)=y (a t) by unfold y a salto; omega] at m
  rw [i,j,k,l,m]
  unfold y b c d e f
  omega

def M : Nat := 2^94*3^13
def indice (L : Nat) : Nat := (6*(L-16384)+7*M-1)/(7*M)

theorem cotas (L : Nat) :
    6*(L-16384) ≤ 7*M*indice L ∧ 7*M*indice L < 6*(L-16384)+7*M := by
  let A := 6*(L-16384)+7*M-1
  have h : 0 < 7*M := by decide +kernel
  have f : 7*M*indice L + A%(7*M) = A := Nat.div_add_mod A (7*M)
  have g := Nat.mod_lt A h
  have j : A+1 = 6*(L-16384)+7*M := Nat.sub_add_cancel (by omega)
  omega

theorem franja (L : Nat) (h : 2^122 ≤ L) :
    let t := indice L
    0 < t ∧ d t < L ∧ L ≤ 16384+7*salto t/6 ∧
    L ≤ 2*a t+1 ∧ 2*a t+1 < 2*L := by
  have ⟨i,j⟩ := cotas L
  generalize indice L = t at *
  dsimp [M, d, a, salto, pasoBase] at *
  omega

#print axioms franja
#print axioms orden
#print axioms visitas
end CuatroIntermedios
