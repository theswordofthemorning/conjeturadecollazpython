/- La última rama antes de la primera cita con un exponente de otro bloque. -/
import SubidasMarcas
namespace Extensiones
open Salidas TresUnos PruebaM

set_option maxRecDepth 130000 in
set_option maxHeartbeats 4500000 in
theorem grande : iterar 54345 (U 3547)=313 := by decide +kernel

theorem anterior {f : Nat} (hf : f=7093 ∨ f=7094) :
    iterar (f+54348) (M f)=313 := by
  have hh := cimas_u (by decide : 0<3547) (e:=f) (by omega)
  rw [sumar,cima,show 54348=3+54345 by decide,sumar,hh,grande]

theorem comun {f : Nat} (hf : f=7093 ∨ f=7094) :
    iterar (f+54349) (M f)=470 := by
  rw [show f+54349=f+54348+1 by omega,sumar,anterior hf]
  decide

theorem vecinos {e : Nat} (he : e=23 ∨ e=24) :
    iterar (e+194) (M e)=470 := by
  have hh := cimas_u (by decide : 0<12) (e:=e) (by omega)
  rw [sumar,cima,show 194=3+191 by decide,sumar,hh]
  decide +kernel

theorem fin_primero {f : Nat} (hf : f=7093 ∨ f=7094) :
    iterar (f+54431) (M f)=1 ∧ ∀ t, t<f+54431 → iterar t (M f)≠1 := by
  constructor
  · rw [show f+54431=f+54349+82 by omega,sumar,comun hf]
    decide +kernel
  intro t ht he
  by_cases hl : t≤f+54349
  · have hh := comun hf
    rw [←Nat.add_sub_of_le hl,sumar t _ (M f),he] at hh
    have := (PruebaM.uno (f+54349-t)).1
    omega
  have ha : ∀ u : Fin 82, iterar u.val 470≠1 := by decide +kernel
  apply ha ⟨t-(f+54349),by omega⟩
  rw [←comun hf,←sumar,Nat.add_sub_of_le (by omega : f+54349≤t)]
  exact he

theorem minimo_cita {f e t u : Nat} (hf : f=7093 ∨ f=7094)
    (hs : ∀ k, iterar k (M e)≠313)
    (he : iterar t (M f)=iterar u (M e)) : f+54349≤t := by
  by_cases hl : t≤f+54348
  · have hh := anterior hf
    rw [←Nat.add_sub_of_le hl,sumar t _ (M f),he,←sumar] at hh
    exact False.elim (hs _ hh)
  omega

#print axioms grande
#print axioms anterior
#print axioms comun
#print axioms vecinos
#print axioms fin_primero
#print axioms minimo_cita
end Extensiones
