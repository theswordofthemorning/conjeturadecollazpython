/- El mínimo de impares por cada 33 pasos es 21. En 34 entradas
   una copia local asegura paridades de los extremos iguales sin reunión. -/
import VentanasLocales
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro TresUnos
open PuenteFases (referencia)
variable {n k x t g : ℕ}

def fases33 : List ℕ := [1,5,7,10,17,25,37,55,82,41,61,91,136,68,34]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tabla33 : ∀ g ∈ fases33, referencia 33 g=g ∧ 21≤PuenteFases.peso 33 g := by
  decide

def Copia34 (x t : ℕ) := ∃ g ∈ fases33,
  ∀ i<34, iterar (t+i) x%2=referencia i g%2

theorem peso_comun (n x g : ℕ)
    (hc : ∀ i<n, iterar i x%2=referencia i g%2) : peso n x=PuenteFases.peso n g := by
  induction n generalizing x g with
  | zero => rfl
  | succ n ih =>
    have h0 : x%2=g%2 := hc 0 (by omega)
    rw [peso,PuenteFases.peso,h0]
    exact congrArg (·+g%2) (ih (T x) (PuenteFases.F g) (fun i hi => hc (i+1) (by omega)))

theorem obstaculo34 (hx : 0<x) (hc : Copia34 x t) : ¬Malo x 33 t := by
  obtain ⟨g,hg,hw⟩ := hc
  obtain ⟨hr,hp⟩ := tabla33 g hg
  have ha := hw 33 (by decide)
  have hb : iterar t x%2=g%2 := hw 0 (by decide)
  rw [hr] at ha
  have hd := peso_comun 33 (iterar t x) g (fun i hi => by rw [←sumar]; exact hw i (by omega))
  have hu := precio 33 (iterar t x)
  rw [hd] at hu
  have hv := (show (2:ℕ)^33<3^21 by decide).trans_le (Nat.pow_le_pow_right (by decide) hp)
  have hz := (Nat.mul_lt_mul_of_pos_right hv (iterado_positivo hx t)).trans_le hu
  unfold Malo Distinta
  rw [←sumar,add_comm 33]
  rw [sumar] at ha
  rw [sumar]
  omega


#print axioms tabla33
#print axioms obstaculo34
end Camaleonas.Intervalos
