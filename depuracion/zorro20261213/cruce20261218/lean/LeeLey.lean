import Transportar
import SerieClases

/-!
  Para las clases visibles con dos relojes, el límite es el peso completo.
  La proporción se toma en la progresión de las consultas. El residuo
  consultado se aplica en cambio a la respuesta, que es el candidato.
-/
namespace Lector
open Finset Filter Topology CollatzLocal CollatzLocal.Power
open Raices IgualdadIdentitaria
open scoped Classical

def respuesta (a b d : ℕ → ℕ) (x : ℕ) := leer x (a x) (b x) (d x)

theorem mismos {x t : ℕ} (F : ℕ → Prop) (h : Minimo t ∧ Identicos x t) :
    Color F x ↔ F t := by
  constructor
  · rintro ⟨m,hm,hf,he⟩
    rwa [← unico hm h.1 he h.2]
  · exact fun e => ⟨t,h.1,e,h.2⟩

variable {a b d : ℕ → ℕ}

theorem abajo (ha : Inferior a b d) :
    Ceiling.CommonDensity (fun x => respuesta a b d x = 0) 1 :=
  lleno (temprano ha)

variable (ha : Superior a) (hb : Tendsto b atTop atTop) (hd : Tendsto d atTop atTop)
include ha hb hd

theorem arriba :
    Ceiling.CommonDensity (fun x => Acierta x (a x) (b x) (d x)) 1 :=
  lleno (encuentra ha hb hd)

theorem ley_visible (F : ℕ → Prop) :
    Ceiling.CommonDensity (fun x => F (respuesta a b d x)) (ley F) :=
  traslada (arriba ha hb hd) (limite F) fun _ h => mismos F h

theorem en_uno :
    Ceiling.CommonDensity (fun x => respuesta a b d x = 1) (atomo 1) :=
  ley_visible ha hb hd (· = 1)

theorem por_padre (r : ℕ) :
    Ceiling.CommonDensity (fun x => respuesta a b d x % MF = r) (carga r) :=
  ley_visible ha hb hd (fun m => m % MF = r)

theorem retirar {r : ℕ} (hr : r ∈ padres) (u s : ℕ) (hu : 0<u) :
    Auditoria.Retira MF r ↔ Tendsto
      (proportion (fun i => respuesta a b d (u*i+s) % MF = r)) atTop (𝓝 0) := by
  rw [←retira hr]
  have h : Tendsto (proportion (fun i => respuesta a b d (u*i+s) % MF = r))
      atTop (𝓝 (carga r)) := por_padre ha hb hd r u s hu
  exact ⟨fun e => e ▸ h, fun e => tendsto_nhds_unique h e⟩

theorem cerrar (u s : ℕ) (hu : 0<u) :
    (∀ x, 0<x → LlegaA1 x) ↔ Tendsto
      (proportion (fun i => respuesta a b d (u*i+s) = 1)) atTop (𝓝 1) := by
  have t : Tendsto (proportion (fun i => respuesta a b d (u*i+s) = 1))
      atTop (𝓝 (atomo 1)) := en_uno ha hb hd u s hu
  constructor
  · intro h
    have eq : atomo 1 = 1 :=
      plena fun m hm => unico hm uno (identicos_refl m) ((llega_a_1_iff m).mp (h m hm.1))
    rwa [eq] at t
  · intro e x hx
    have a1 : ley (· = 1) = 1 := tendsto_nhds_unique t e
    have z : ley (fun m => ¬m=1) = 0 := by linarith only [a1,complemento (· = 1)]
    obtain ⟨m,hm,he,_⟩ := existe hx
    have eq : m=1 := not_not.mp (nula.mp z m hm)
    exact (llega_a_1_iff x).mpr (by rwa [eq] at he)

#print axioms abajo
#print axioms arriba
#print axioms ley_visible
#print axioms en_uno
#print axioms por_padre
#print axioms retirar
#print axioms cerrar
end Lector
