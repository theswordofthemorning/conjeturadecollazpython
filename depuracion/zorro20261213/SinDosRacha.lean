/- Una sola comprobación conjunta para el centro y la derecha en
   todas las rachas de una progresión, sin pedir visita izquierda. -/
import AntesBloque
import ArbolFinito
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 4000000
attribute [local irreducible] iterar peso T

theorem regresaSinDos {n H K a : Nat} (l : a≤K) (r : 2^K∣iterar H n+1)
    (s : SinDos n (H+K)) : SinDos n (H+a) := by
  induction l with
  | refl => exact s
  | @step k l ih =>
    have g := (racha _ _).mpr r k (by omega)
    rw [←Salidas.sumar] at g
    change SinDos n (H+k+1) at s
    exact ih (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k≤k+1)) r) (antesImpar g s)

theorem trasRacha {n H a : Nat} (r : 2^a∣iterar H n+1) :
    SinDos n (H+a) ↔
    ¬Listo n (H+a) (peso H n+2+a) (iterar a (iterar H n)) ∧
    ¬Listo n (H+a) (peso H n+2+1+a) (iterar a (3*iterar H n+2)) := by
  obtain ⟨z,e⟩ := r
  have d : 3*iterar H n+2+1=2^a*(3*z) := by rw [Nat.mul_left_comm]; omega
  have v := unos e
  have w := unos d
  rw [Nat.mul_left_comm] at w
  unfold SinDos
  rw [sumaPesos,Salidas.sumar,pesoUnos (show 2^a∣_ from ⟨_,e⟩),
      show iterar a (3*iterar H n+2)=3*iterar a (iterar H n)+2 by omega,
      show peso H n+a+2=peso H n+2+a by omega,
      show peso H n+2+a+1=peso H n+2+1+a by omega]

theorem extiendeSinDos {n H K a : Nat} (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r : 2^a∣iterar H n+1) (s : SinDos n (H+min a K)) : SinDos n (H+a) := by
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) r
  have v : 2^a∣3*iterar H n+2+1 := by
    rw [show 3*iterar H n+2+1=3*(iterar H n+1) by omega]
    exact Nat.dvd_mul_left_of_dvd r 3
  rw [trasRacha d] at s
  rw [trasRacha r,cortaListo (H:=H) (p:=peso H n+2) (by omega) (by omega) r b,
      cortaListo (H:=H) (p:=peso H n+2+1) (by omega) (by omega) v b]
  exact s

theorem todaProgresion {n H K k t a : Nat}
    (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r : 2^K ∣ iterar H (n+9*2^H*k)+1)
    (s : ∀ i, SinDos (n+9*2^H*k+9*2^(H+K)*i) (H+K))
    (u : 2^a ∣ iterar H (n+9*2^H*t)+1) : SinDos (n+9*2^H*t) (H+a) := by
  apply extiendeSinDos (K:=K) (by rwa [(alzarNueve _ _ _).2]) u
  obtain ⟨d,o,g⟩ := indiceDesde n H K (max k t)
  obtain ⟨i,_,e⟩ := mismaRacha (show k≤d by omega) r g
  have sd : SinDos (n+9*2^H*d) (H+K) := by rw [e]; exact s i
  have vd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right a K)) g
  have vt := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) u
  obtain ⟨j,_,f⟩ := mismaRacha (show t≤d by omega) vt vd
  have v := regresaSinDos (Nat.min_le_right a K) g sd
  rw [f] at v
  exact bajaDos v

#print axioms regresaSinDos
#print axioms extiendeSinDos
#print axioms todaProgresion
end RamaImpar
