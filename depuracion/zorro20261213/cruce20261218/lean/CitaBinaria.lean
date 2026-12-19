import ProgresionC

/-!
  En el reloj clásico bastan los bits que podría consumir cada entrada.
  Si las dos fechas son paradas de T se puede omitir el bit de paridad
  que habría leído la conversión de una cita par.
-/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}
variable {v m r s t : ℕ}

theorem paso_mas (hx : clock x i=s+r) (hr : r≤1) (hk : s≤clock x k) :
    i≤k+1 ∧ (k < i → s=clock x k) := by
  have h1 : clock x i ≤ clock x k+1 := by omega
  have h2 : clock x k < clock x (k+1) := reloj_crece x (Nat.lt_succ_self k)
  exact ⟨le_of_not_gt (fun h => by have := reloj_crece x h; omega),
    fun h => by have := reloj_crece x h; omega⟩

theorem alineacion (he : collatz^[s] x=collatz^[t] y) :
    ∃ i j, clock x i=s+extra (collatz^[s] x) ∧ clock y j=t+extra (collatz^[t] y) ∧
      advance x i=advance y j := by
  obtain ⟨i,hi⟩ := alinea x s
  obtain ⟨j,hj⟩ := alinea y t
  refine ⟨i,j,hi,hj,?_⟩
  rw [←ordinary,←ordinary,hi,hj,Nat.add_comm s,Nat.add_comm t,
    Function.iterate_add_apply,Function.iterate_add_apply,he]

theorem replica (hr : r≤1) (hi : clock (a*u+b) i=s+r) (hj : clock (c*u+d) j=t+r)
    (he : advance (a*u+b) i=advance (c*u+d) j)
    (hg : Iguales a (a*u+b) i c (c*u+d) j)
    (ha : a*v ≡ a*u [MOD 2^s]) (hc : c*v ≡ c*u [MOD 2^t]) :
    collatz^[s] (a*v+b)=collatz^[t] (c*v+d) := by
  by_cases h : i≤s ∨ j≤t
  · have hu : a*v ≡ a*u [MOD 2^i] := by
      rcases h with h|h
      · exact ha.of_dvd (pow_dvd_pow 2 h)
      exact misma_base (show Iguales c (c*u+d) j a (a*u+b) i from Eq.symm hg)
        (hc.of_dvd (pow_dvd_pow 2 h))
    obtain ⟨hm,h1,h2⟩ := misma_cita hg he hu
    exact completa hr (h1.trans hi) (h2.trans hj) hm
  have h1 : s < i := by omega
  have h2 : t<j := by omega
  have h3 := reloj_crece (a*u+b) h1
  have h4 := reloj_crece (c*u+d) h2
  have hs : clock (a*u+b) s=s := by unfold clock at *; omega
  have ht : clock (c*u+d) t=t := by unfold clock at *; omega
  have hv : Iguales a (a*u+b) s c (c*u+d) t := by
    unfold Iguales at *
    unfold clock at *
    rw [show oddCount (a*u+b) i=0 by omega,show oddCount (c*u+d) j=0 by omega,
        show i=s+1 by omega,show j=t+1 by omega,pow_succ,pow_succ (2:ℕ) s] at hg
    rw [show oddCount (a*u+b) s=0 by omega,show oddCount (c*u+d) t=0 by omega]
    rw [←mul_assoc,←mul_assoc] at hg
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0<2) hg
  have e : advance (a*u+b) s = advance (c*u+d) t := by
    have a' := ordinary (a*u+b) s
    have b' := ordinary (c*u+d) t
    rw [hs] at a'
    rw [ht] at b'
    exact (a'.symm.trans (completa hr hi hj he)).trans b'
  obtain ⟨hm,hv1,hv2⟩ := misma_cita hv e ha
  exact completa (by decide : 0≤1) (hv1.trans hs) (hv2.trans ht) hm

theorem dos_residuos (hu : cumple u) (had : admite h u) (hp : coef h a b) (hq : coef h c d)
    (hs : TempranoC (E h u) u s) (ht : TempranoC (E h u) u t)
    (he : collatz^[s] (a*u+b)=collatz^[t] (c*u+d))
    (ha : a*v ≡ a*u [MOD 2^s]) (hc : c*v ≡ c*u [MOD 2^t]) :
    collatz^[s] (a*v+b)=collatz^[t] (c*v+d) := by
  obtain ⟨i,j,hi,hj,hm⟩ := alineacion he
  have h1 := (reserva hu had hp).hora hs hi
  have h2 := (reserva hu had hq).hora ht hj
  rw [he] at hi
  exact replica (by unfold extra;split <;> omega) hi hj hm (aplica hu had hp hq h1 h2 hm) ha hc

end
#print axioms paso_mas
#print axioms alineacion
#print axioms replica
#print axioms dos_residuos
end Escalas
