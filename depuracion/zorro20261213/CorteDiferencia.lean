/- Decidir la visita dentro de una nueva racha de impares usando
   sólo las alturas y pesos al inicio de ella. -/
import LimiteDiferencia
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3100000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

def PruebaD (l z y e : Nat) : Prop :=
  let d := 3^e*(z+1)-(y+1)
  let j := min l (4*e)
  y+1≤3^e*(z+1) ∧ d<2^e ∧ queda j d=0 ∧ gastados j d=e

theorem pruebaD {l z y e : Nat} (r : 2^l ∣ z+1) :
    PruebaD l z y e ↔ iterar l y=iterar l z ∧ peso l y+e=l := by
  unfold PruebaD
  dsimp only
  rw [←acotaD]
  constructor
  · rintro ⟨u,b⟩
    exact (coincideD r (Nat.add_sub_of_le u)).mpr b
  · rintro ⟨u,g⟩
    obtain ⟨b,t⟩ := r
    have m := (errorAumentado l y).1
    rw [u,unos t,show 2^l*(3^l*b)=3^l*(z+1) by rw [t]; ac_rfl,
        show 3^l=3^(peso l y)*3^e by rw [←Nat.pow_add,g],Nat.mul_assoc] at m
    have f := Nat.le_of_mul_le_mul_left m (Nat.pow_pos (by decide))
    exact ⟨f,(coincideD (show 2^l ∣ z+1 from ⟨b,t⟩) (Nat.add_sub_of_le f)).mp ⟨u,g⟩⟩

def FuncionaD (n s q x h l : Nat) : Prop :=
  ∃ k, 1≤k ∧ k≤h-peso h x ∧ (8≤k ∨ admite28 n (12-k)) ∧
    let y := 3^(s-k)*q-1
    let e := peso h y-(peso h x+k)
    peso h x+k≤peso h y ∧ PruebaD l (iterar h x) (iterar h y) e

theorem corteD {n s q x h l : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+17≤s) (r : 2^l ∣ iterar h x+1) :
    Directa n (16+s+h+l) ↔ FuncionaD n s q x h l := by
  have w : peso (h+l) x=peso h x+l := by rw [sumaPesos,pesoUnos r]
  have b : h+l-peso (h+l) x=h-peso h x := by omega
  rw [Nat.add_assoc (16+s),nivelesRatón p e c (by omega : 4*(h+l-peso (h+l) x)+17≤s),b]
  constructor
  · rintro ⟨k,kl,kh,a,t⟩
    let y := 3^(s-k)*q-1
    have hq : 0<q := by
      cases q with
      | zero => rw [Nat.mul_zero] at c; omega
      | succ => omega
    have f := Nat.mul_pos (Nat.pow_pos (n:=s-k) (by decide : 0<3)) hq
    have z : y+1=3^(s-k)*q := by unfold y; omega
    change iterar (h+l) y=iterar (h+l) x at t
    have g := mismoPeso c z (by omega : h+l-peso (h+l) x<s) t
    rw [sumaPesos] at g
    have d := cantidad l (iterar h y)
    rw [Salidas.sumar,Salidas.sumar h l x] at t
    refine ⟨k,kl,kh,a,?_⟩
    change peso h x+k≤peso h y ∧ PruebaD l (iterar h x) (iterar h y)
      (peso h y-(peso h x+k))
    exact ⟨by omega,(pruebaD r).mpr ⟨t,by omega⟩⟩
  · rintro ⟨k,kl,kh,a,_,t⟩
    refine ⟨k,kl,kh,a,?_⟩
    rw [Salidas.sumar,Salidas.sumar h l x]
    exact ((pruebaD r).mp t).1

theorem mesetaD {n s q x h l : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (e : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+17≤s) (r : 2^l ∣ iterar h x+1) :
    Directa n (16+s+h+l) ↔ Directa n (16+s+h+min l (4*(h-peso h x))) := by
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left l (4*(h-peso h x)))) r
  rw [corteD p e c hs r,corteD p e c hs d]
  unfold FuncionaD
  apply exists_congr
  intro k
  have b := cantidad h (3^(s-k)*q-1)
  have f : min (min l (4*(h-peso h x))) (4*(peso h (3^(s-k)*q-1)-(peso h x+k))) =
      min l (4*(peso h (3^(s-k)*q-1)-(peso h x+k))) := by omega
  unfold PruebaD
  dsimp only
  rw [f]

#print axioms pruebaD
#print axioms corteD
#print axioms mesetaD
end RamaImpar
