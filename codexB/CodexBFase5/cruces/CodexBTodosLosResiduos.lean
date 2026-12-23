import CodexBPlazoParaTodoModulo

/- Codex B · Para cada módulo, a partir de cierto peso y para toda
   fecha suficientemente grande en función de ese peso, cada clase
   llega simultáneamente a cada positivo que no es múltiplo de tres.
   Se pueden ordenar los bloques de preimágenes por destino. -/
namespace CodexBTodosLosResiduos
open Salidas (iterar)
open Reinicios (peso)
open CodexBSemillaDeProgresion (B C)
open CodexBVentanaTernaria (largo)
open CodexBPlazoParaTodoModulo (Elegido coloca orden umbral)
attribute [local irreducible] Salidas.T iterar peso
variable {M h q d P k s L N K x : ℕ}
set_option maxHeartbeats 1700000

def Bloque (M N K : ℕ) :=
  ∃ R : ℕ → ℕ → ℕ,
    (∀ a<M, ∀ w, w%3≠0 → R a w%M=a ∧ iterar N (R a w)=w ∧ peso N (R a w)=K) ∧
    (∀ a<M, ∀ b<M, ∀ w v, w%3≠0 → v%3≠0 → w<v → R a w<R b v)

theorem construye (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (b : 0<s) (g : Nat.Coprime 3 s) (f : q.totient=3^k*s) (r : d≤P)
    (h₁ : largo (P+(q-1)+k+h)*s≤L) (h₂ : 6*C (P+(q-1)+k) h q≤2^L) :
    Bloque (B d h q) (d+P+2*(q-1)+k+L) (P+(q-1)+k+1) := by
  let F := Elegido (B d h q) h q (d+P+2*(q-1)+k) (P+(q-1)+k) L
  have e (a : ℕ) (m : a<B d h q) (w : ℕ) (t : w%3≠0) : ∃ x, F a w x :=
    coloca l o c b g f (by omega) h₁ h₂
      (CodexBCubrirSinDesfase.uniforme l o c m r le_rfl k) t
  classical
  let R := fun a w=> if u : ∃ x, F a w x then u.choose else 0
  have p (a : ℕ) (m : a<B d h q) (w : ℕ) (t : w%3≠0) : F a w (R a w) := by
    unfold R;rw [dite_eq_left (e a m w t)];exact (e a m w t).choose_spec
  refine ⟨R,?_,?_⟩
  · intro a m w t
    have v := p a m w t
    exact ⟨v.1,v.2.2.1,v.2.2.2.1⟩
  intro a m b₁ m₁ w v t u y
  exact orden y h₂ (p a m w t) (p b₁ m₁ v u)

theorem todas (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (b : 0<s) (g : Nat.Coprime 3 s) (f : q.totient=3^k*s) (r : d≤P) (h : ℕ) :
    ∃ N₀, ∀ N≥N₀, Bloque (B d h q) N (P+(q-1)+k+1) := by
  obtain ⟨L,t,u⟩ := umbral P h q k s
  refine ⟨d+P+2*(q-1)+k+L,?_⟩
  intro N a
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le a
  rw [e,Nat.add_assoc _ L]
  exact construye l o c b g f r (t.trans (Nat.le_add_right _ _))
    (u.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem universal (p : 0<M) :
    ∃ K₀, ∀ K≥K₀, ∃ N₀, ∀ N≥N₀, Bloque M N K := by
  obtain ⟨d,h,q,l,o,c,rfl⟩ := CodexBCualquierProgresion.separa p
  obtain ⟨k,s,b,g,f⟩ := CodexBElevarLaPosicion.periodo_auxiliar l
  refine ⟨d+(q-1)+k+1,?_⟩
  intro K t
  let P := K-((q-1)+k+1)
  have u : d≤P := by unfold P;omega
  rw [show K=P+(q-1)+k+1 by unfold P;omega]
  exact todas l o c b g f u h

theorem necesario (p : 0<x) (e : 0<peso N x) : iterar N x%3≠0 := by
  induction N generalizing x with
  | zero => rw [peso] at e;omega
  | succ n ih =>
    rw [iterar]
    by_cases h : 0<peso n (Salidas.T x)
    · exact ih (CodexBEntradaDeTodos.positivoT p) h
    have t : Salidas.T x=2^n*iterar n (Salidas.T x) :=
      (CodexBTrazo.nulo n).mp ⟨rfl,by omega⟩
    rw [peso] at e
    have u : Salidas.T x%3≠0 := by rw [Salidas.T,ite_eq_right (by omega)];omega
    rw [t] at u
    intro q
    apply u
    rw [Nat.mul_mod,q,mul_zero,Nat.zero_mod]

end CodexBTodosLosResiduos
#print axioms CodexBTodosLosResiduos.construye
#print axioms CodexBTodosLosResiduos.todas
#print axioms CodexBTodosLosResiduos.universal
#print axioms CodexBTodosLosResiduos.necesario
