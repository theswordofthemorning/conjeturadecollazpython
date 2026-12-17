/- De las doce clases de unidades a todos los índices del intervalo. -/
import BandaDoce

namespace Banda
open Salidas Copa TresUnos

theorem quitar_tres (n : Nat) (hn : 0<n) :
    ∃ t k, n=3^t*k ∧ k%3≠0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n%3=0
    · obtain ⟨t,k,hk,hu⟩ := ih (n/3) (by omega) (by omega)
      exact ⟨t+1,k,by rw [Nat.pow_succ', Nat.mul_assoc,← hk]; omega,hu⟩
    exact ⟨0,n,by simp,he⟩

theorem vecino {Y n : Nat} (hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤n) (hu : n≤36*Y) : Une n (n+1) := by
  obtain ⟨t,k,hk,hk3⟩ := quitar_tres n (by omega)
  induction t generalizing n k with
  | zero =>
    simp at hk
    exact unidad hY h hl (by omega) (by omega)
  | succ t ih =>
    let v := 3^t*k
    have he : n=3*v := by rw [hk,Nat.pow_succ',Nat.mul_assoc]
    have hf : Une n (2*v) := by rw [he]; exact (doble_triple v (by omega)).inv
    by_cases ha : n≤27*Y ∨ v%3≠0
    · have hh : Une (4*v) (4*v+1) := by
        rcases ha with ha|ha
        · apply ih (k:=4*k) (by omega) (by omega) _ (by omega)
          exact Nat.mul_left_comm _ _ _
        · exact unidad hY h (by omega) (by omega) (by omega)
      have hj : Une (4*v+1) (n+1) := by rw [he]; exact sube v
      have hp : Une (2*v) (4*v) := by
        rw [show 4*v=2*(2*v) by omega]
        exact h (2*v) (by omega) (by omega)
      exact hf.encadena (hp.encadena (hh.encadena hj))
    · have hb : Une (2*v) (2*v+1) := by
        apply ih (k:=2*k) (by omega) (by omega) _ (by omega)
        exact Nat.mul_left_comm _ _ _
      have hc := unidad (n:=2*v+1) hY h (by omega) (by omega) (by omega)
      have hd : Une (2*v+2) (n+3) := by
        rw [show 2*v+2=2*(v+1) by omega,show n+3=3*(v+1) by omega]
        exact doble_triple _ (by omega)
      have hh := unidad (n:=n+1) hY h (by omega) (by omega) (by omega)
      have hj := unidad (n:=n+2) hY h (by omega) (by omega) (by omega)
      exact hf.encadena (hb.encadena (hc.encadena (hd.encadena (hh.encadena hj).inv)))

theorem intervalo {Y n : Nat} (hY : 0<Y) (h : Hipotesis Y)
    (hl : 9*Y≤n) (hu : n≤36*Y) : Une n (9*Y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n+1=9*Y
    · rw [he]; exact identidad _
    have hp := vecino (n:=n) hY h (by omega) (by omega)
    exact hp.inv.encadena (ih (by omega) (by omega))

theorem entrar {Y n : Nat} (hY : 0<Y) (h : Hipotesis Y)
    (hn : 0<n) (hu : n≤36*Y) : Une n (9*Y) := by
  suffices aux : ∀ a k, 0<k → k≤36*Y → 9*Y≤k+a → Une k (9*Y) by
    exact aux (9*Y) n hn hu (by omega)
  intro a
  induction a with
  | zero =>
    intro k _ hk he
    exact intervalo hY h (by omega) hk
  | succ a ih =>
    intro k hk hu he
    by_cases hl : 9*Y≤k
    · exact intervalo hY h hl hu
    exact (baja k hk).inv.encadena (ih (4*k-1) (by omega) (by omega) (by omega))

theorem hasta {Y : Nat} (hY : 0<Y) (h : Hipotesis Y) :
    ∀ n, 0<n → n≤72*Y → Llega n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hu
    by_cases hp : n%2=0
    · rw [← un_paso n,paso (n/2) (by omega)]
      exact ih (n/2) (by omega) (by omega) (by omega)
    have ht := (entrar (n:=n/2+1) hY h (by omega) (by omega)).encadena
      (entrar (n:=1) hY h (by omega) (by omega)).inv
    unfold Une at ht
    rw [show 2*(n/2+1)-1=n by omega] at ht
    exact (mismo_fin ht).mpr ⟨0,rfl⟩

#print axioms hasta
end Banda
