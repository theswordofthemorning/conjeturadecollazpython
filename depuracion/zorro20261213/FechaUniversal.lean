/- Toda terna sin profundidad uniforme tiene la misma demora
   para rachas de al menos dos impares, sin distinguir padres. -/
import ParTerna
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem uniformeDesde {n H a t : Nat} (p : 0<n) (c : HayDos n H)
    (r : 2^a ∣ iterar H (n+9*2^H*t)+1)
    (d : Directa (n+9*2^H*t) (H+a)) : Uniforme n H := by
  obtain ⟨i,b⟩ := indiceImpar n H (3*(H-peso H n))
  exact suficiente p c b (necesario p (tresPares _ _ (by omega)) b r d)

theorem creceSiEspera {n H : Nat} (p : 0<n) (c : HayDos n H) (u : ¬Uniforme n H) :
    9*2^H≤3^(peso H n+2) := by
  apply Nat.le_of_not_gt
  intro l
  have f : PotencialF n H := by
    refine ⟨_,0,iterarPos p H,?_,Or.inr ?_⟩
    · exact ⟨by simp [iterar],by simp [peso],by simpa [peso] using Nat.le_of_lt l⟩
    · simpa [peso] using l
  exact u (uniformeDesde (a:=0) p c (by simp) ((enTestigo p).mp f))

theorem fechaUniversal {n H t a z : Nat} (p : 0<n) (c : HayDos n H) (u : ¬Uniforme n H)
    (r : iterar H (n+9*2^H*t)+1=2^a*(3*z)) (o : z%2=1) (i : Nat) :
    Directa (n+9*2^H*t) (H+i) ↔ a+2≤i ∨
      (i=a+1 ∧ a<2 ∧ RelojCero (n+9*2^H*t) (H+a+1)) := by
  have pos : 0<n+9*2^H*t := by omega
  have v : ¬Directa (n+9*2^H*t) (H+a) :=
    fun f => u (uniformeDesde p c ⟨_,r⟩ f)
  have w := bordeTerna pos r o
  constructor
  · intro f
    by_cases b : i≤a
    · exact False.elim (v (prolonga f (by omega)))
    by_cases q : a+2≤i
    · exact Or.inl q
    have g : H+i=H+a+1 := by omega
    rw [g] at f
    have d := (w.mp f).resolve_left v
    refine Or.inr ⟨by omega,?_,d⟩
    have l := creceSiEspera p c u
    rw [←(alzarNueve H n t).2] at l
    exact Nat.lt_of_not_ge fun j => sinCeroTerna r o l j d
  · rintro (l|⟨eq,_,g⟩)
    · obtain ⟨y,e,left,right⟩ := subeDos c t
      have a1 := r
      rw [Nat.mul_left_comm] at a1
      rw [show y=2^a*z by omega] at left right
      rw [Nat.mul_left_comm] at right
      exact prolonga (dosListos o r rfl left right) (by omega)
    · rw [eq,←Nat.add_assoc]
      exact w.mpr (Or.inr g)

#print axioms uniformeDesde
#print axioms creceSiEspera
#print axioms fechaUniversal
end RamaImpar
