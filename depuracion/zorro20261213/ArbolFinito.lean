/- Árbol finito de fórmulas directas en una progresión con terna.
   Un solo corte en un solo origen decide la profundidad uniforme. -/
import FamiliaTerna
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

def PotencialF (n h : Nat) := Potencial n h (peso h n+2) (iterar h n)

theorem enTestigo {n h : Nat} (p : 0<n) : PotencialF n h ↔
    Directa (n+9*2^h*(8*iterar h n)) h := by
  rw [directaListo (by omega),(alzarNueve h n _).1,(alzarNueve h n _).2]
  exact ⟨fun v => desdePotencial p v (Nat.le_refl _),potencialDeListo (iterarPos p h)⟩

theorem subeF {n H : Nat} (p : 0<n) (f : Directa n H) (t : Nat) :
    Directa (n+9*2^H*t) H := by
  rw [directaListo (by omega),(alzarNueve H n t).1,(alzarNueve H n t).2]
  exact subeListo ((directaListo p H).mp f) t

theorem indiceDesde (n H K r : Nat) :
    ∃ t, r≤t ∧ 2^K ∣ iterar H (n+9*2^H*t)+1 := by
  obtain ⟨t,u⟩ := indiceImpar (n+9*2^H*r) H K
  exact ⟨r+t,by omega,by rwa [Nat.mul_add,←Nat.add_assoc]⟩

theorem necesario {n H K r t a : Nat} (p : 0<n)
    (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r0 : 2^K ∣ iterar H (n+9*2^H*r)+1)
    (ra : 2^a ∣ iterar H (n+9*2^H*t)+1)
    (f : Directa (n+9*2^H*t) (H+a)) : PotencialF (n+9*2^H*r) (H+K) := by
  let l := min a K
  have bl : 2^(K+1)*3^(H-peso H (n+9*2^H*t))<3^(K+1) := by
    rwa [(alzarNueve H n t).2]
  have v : Directa (n+9*2^H*t) (H+l) := (mesetaUniversal (by omega) ra bl).mp f
  obtain ⟨d,o,g⟩ := indiceDesde n H K (max r t)
  have va := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) ra
  have vd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right a K)) g
  obtain ⟨i,_,e⟩ := mismaRacha (show t≤d by omega) va vd
  have w : Directa (n+9*2^H*d) (H+K) := by
    rw [e]
    exact prolonga (subeF (by omega) v i) (by unfold l; omega)
  obtain ⟨j,_,u⟩ := mismaRacha (show r≤d by omega) r0 g
  rw [u,directaListo (by omega),(alzarNueve (H+K) _ j).1,(alzarNueve (H+K) _ j).2] at w
  exact potencialDeListo (iterarPos (by omega) (H+K)) w

theorem suficiente {n H K r : Nat} (p : 0<n) (c : HayDos n H)
    (r0 : 2^K ∣ iterar H (n+9*2^H*r)+1)
    (a : PotencialF (n+9*2^H*r) (H+K)) : Uniforme n H := by
  let u := 8*iterar (H+K) (n+9*2^H*r)
  refine ⟨_,cubreDos (R:=r+2^K*u) (K:=K) c ?_⟩
  intro t b v
  obtain ⟨i,d,e⟩ := mismaRacha (show r≤t by omega) r0 v
  have l : u≤i := Nat.le_of_mul_le_mul_left (by omega : 2^K*u≤2^K*i) (Nat.two_pow_pos _)
  rw [e,directaListo (by omega),(alzarNueve (H+K) _ i).1,(alzarNueve (H+K) _ i).2]
  exact desdePotencial (by omega) a l

theorem decideArbol {n H K r : Nat} (p : 0<n) (c : HayDos n H)
    (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r0 : 2^K ∣ iterar H (n+9*2^H*r)+1) :
    Uniforme n H ↔ PotencialF (n+9*2^H*r) (H+K) := by
  refine ⟨?_,suficiente p c r0⟩
  rintro ⟨d,u⟩
  obtain ⟨t,v⟩ := indiceImpar n H d
  exact necesario p b r0 v (u t)

#print axioms enTestigo
#print axioms necesario
#print axioms suficiente
#print axioms decideArbol
end RamaImpar
