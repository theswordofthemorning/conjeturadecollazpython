/- Una visita afín y una reunión local con igual peso se componen
   usando la misma cifra del origen en los dos sitios. -/
import TestigoProgresion
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2000000
attribute [local irreducible] iterar peso T

def ReuneIgual (L x y : Nat) : Prop :=
  iterar L x=iterar L y ∧ peso L x=peso L y

theorem trasladaIgual {L x y : Nat} (r : ReuneIgual L x y) (t : Nat) :
    ReuneIgual L (x+2^L*t) (y+2^L*t) := by
  unfold ReuneIgual
  rw [(alzar L x t).1,(alzar L y t).1,(alzar L x t).2,(alzar L y t).2,r.1,r.2]
  exact ⟨rfl,rfl⟩

theorem mismaDiferencia {L x y X Y : Nat} (r : ReuneIgual L x y)
    (e : X+y=Y+x) (c : X%2^L=x%2^L) : ReuneIgual L X Y := by
  obtain ⟨b,a,u⟩ := Nat.mod_eq_mod_iff.mp c
  have t := trasladaIgual r a
  have f : X+2^L*b=x+2^L*a := by rw [Nat.mul_comm (2^L) b,Nat.mul_comm (2^L) a]; omega
  rw [←f,show y+2^L*a=Y+2^L*b by omega] at t
  unfold ReuneIgual at t
  rw [(alzar L X b).1,(alzar L Y b).1,(alzar L X b).2,(alzar L Y b).2] at t
  have w := t.2
  rw [w] at t
  exact ⟨Nat.add_right_cancel t.1,w⟩

theorem desplazada {n H y L : Nat} (v : Listo n H (peso H n+2) y)
    (r : ReuneIgual L (iterar H n) y) : Directa n (H+L) := by
  have f := sigueListo v L
  apply daDirecta
  rw [Salidas.sumar,sumaPesos,r.1,r.2]
  rwa [Nat.add_right_comm (peso H n) 2] at f

theorem desplazadaClase {n H y L x z : Nat} (v : Listo n H (peso H n+2) y)
    (r : ReuneIgual L x z) (e : iterar H n+z=y+x) (t : Nat)
    (c : (iterar H n+3^(peso H n+2)*t)%2^L=x%2^L) :
    Directa (n+9*2^H*t) (H+L) := by
  have f := subeListo v t
  rw [←(alzarNueve H n t).2] at f
  apply desplazada f
  rw [(alzarNueve H n t).1,(alzarNueve H n t).2]
  exact mismaDiferencia r (by omega) c

#print axioms mismaDiferencia
#print axioms desplazadaClase
end RamaImpar
