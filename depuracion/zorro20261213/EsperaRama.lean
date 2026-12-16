/- Saltos de longitud libre. Si faltan datos en i se acepta saltar fuera
   del prefijo, al precio de todas las posiciones restantes. -/
import SieteRelojes
namespace EsperaRama
open Salidas Copa TresUnos SaltoTrece SieteRelojes
set_option maxHeartbeats 1800000

def Coste (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Coste d k+(d k-1)

def Valido (x N : Nat) (d : Nat → Nat) : Prop :=
  ∀ i<N, 0<d i ∧ (N<i+d i ∨ Junta (destino x i) (destino x (i+d i)))

def En (x N j k : Nat) : Prop := N<k ∨ Junta (destino x j) (destino x k)

theorem avanza {x N j i d} (h : En x N j i) (u : i<N) (p : Valido x N d) :
    En x N j (i+d i) := by
  rcases (p i u).2 with a|a
  · exact Or.inl a
  rcases h with g|g
  · omega
  exact Or.inr (trans g a)

theorem separados {x N k} (a : En x N 0 k) (b : En x N 1 k)
    (p : ¬Junta (destino x 0) (destino x 1)) : N<k := by
  rcases a with a|a
  · exact a
  rcases b with b|b
  · exact b
  exact (p (trans a (vuelta b))).elim

theorem frontera {x N d} (h : Valido x N d)
    (p : ¬Junta (destino x 0) (destino x 1)) {k : Nat} (u : k≤N) :
    ∃ a b, k≤a ∧ k≤b ∧ En x N 0 a ∧ En x N 1 b ∧ a+b≤1+k+Coste d k := by
  induction k with
  | zero => exact ⟨0,1,by decide,by decide,Or.inr ⟨0,0,rfl⟩,Or.inr ⟨0,0,rfl⟩,by simp [Coste]⟩
  | succ k ih =>
    obtain ⟨a,b,l,r,g,f,e⟩ := ih (by omega)
    have y := (h k u).1
    rw [Coste]
    by_cases s : a=k
    · subst a
      have z : k≠b := by intro c; subst b; have := separados g f p; omega
      exact ⟨_,b,by show k+1≤k+d k; omega,by omega,avanza g u h,f,by omega⟩
    by_cases t : b=k
    · subst b
      exact ⟨a,k+d k,by omega,by omega,g,avanza f u h,by omega⟩
    exact ⟨a,b,by omega,by omega,g,f,by omega⟩

theorem une {x N d} (h : Valido x N d) (b : Coste d N<N) : Junta x (9*x+2) := by
  have e : destino x 0=x := by unfold destino; simp
  rw [←e,←siguiente x 0]
  apply Classical.byContradiction
  intro p
  obtain ⟨a,c,l,r,g,f,t⟩ := frontera h p (Nat.le_refl N)
  have z : a=N := by omega
  have y : c=N := by omega
  subst a c
  have := separados g f p
  omega

theorem media : 2*99^2 < 141^2 := by decide

#print axioms avanza
#print axioms separados
#print axioms frontera
#print axioms une
#print axioms media
end EsperaRama
