/- Enlace directo fijo y espera arbitraria para descender en la propia órbita. -/
import CadaPrefijo
import Vigentes
import ArbolFinito
namespace RamaImpar
open Salidas Reinicios
set_option maxRecDepth 8000
set_option maxHeartbeats 2800000

def EnPie (H n : Nat) := Vigentes.mide H n 1 1 32 (32*3^H)=true

def Adelanto (n H : Nat) : Prop :=
  ∀ K, ∃ i, i<2^K ∧ ∀ z,
    let N := n+9*2^H*(i+2^K*z)
    Directa N H ∧ ∀ j, j≤H+K → N≤iterar j N

theorem firme {H n : Nat} (e : EnPie H n) (t : Nat) :
    ∀ j, j≤H → n+9*2^H*t≤iterar j (n+9*2^H*t) := by
  let N := n+9*2^H*t
  have a : EnPie H N := by
    unfold N EnPie
    rw [show 9*2^H*t=2^H*(9*t) by ac_rfl,Vigentes.mide_alzar]
    exact e
  have b : Vigentes.Banda H N 32 (32*3^H) := by
    intro j p l
    simpa only [Nat.mul_one] using Vigentes.lee a j p l
  intro j h
  by_cases p : j=0
  · subst j; simp [iterar]
  exact Nat.le_of_mul_le_mul_left (Vigentes.altura b j (by omega) h) (by decide)

theorem noBajaRacha {x K : Nat} (d : 2^K ∣ x+1) {i : Nat} (l : i≤K) :
    x≤iterar i x := by
  obtain ⟨q,a⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) d
  have f := unos a
  have g := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) i)
  omega

theorem adelanto {n H : Nat} (p : 0<n) (e : EnPie H n) (v : Directa n H) :
    Adelanto n H := by
  intro K
  obtain ⟨i,b,u⟩ := elegirCifra (iterar H n+1) 0 (3^(peso H n+2)) K (imparTres _)
  refine ⟨i,b,?_⟩
  intro z N
  refine ⟨subeF p v _,?_⟩
  intro j l
  by_cases h : j≤H
  · exact firme e _ j h
  have d : 2^K ∣ iterar H N+1 := by
    unfold N
    rw [(alzarNueve H n _).1,Nat.add_right_comm]
    exact Nat.dvd_of_mod_eq_zero (by rw [u,Nat.zero_mod])
  rw [show j=H+(j-H) by omega,Salidas.sumar]
  exact Nat.le_trans (firme e _ H (Nat.le_refl H)) (noBajaRacha d (by omega))

theorem caso27 : Adelanto 399310875 31 := by
  apply adelanto (by decide) (by unfold EnPie; decide +kernel)
  apply daDirecta
  exact ⟨379033371,23,by decide,by decide,by unfold Alcanza; decide +kernel⟩

#print axioms firme
#print axioms adelanto
#print axioms caso27
end RamaImpar
