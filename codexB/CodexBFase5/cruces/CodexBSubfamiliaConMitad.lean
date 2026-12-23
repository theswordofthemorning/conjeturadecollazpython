import CodexBPosicionDeLaMitad
import CodexBAjusteEnlace

/- Codex B · Detrás de la racha queda libre la palabra binaria
   siguiente. Se dan los bits y tritos por debajo del padre. -/
namespace CodexBSubfamiliaConMitad
open Salidas (iterar)
open CodexBAjusteEnlace (rectangulo_pos)
open CodexBPosicionDeLaMitad (Zona)
attribute [local irreducible] Salidas.T iterar

def X (m b L v n : ℕ) :=
  65535+589824*(3^(b-2)*(v+2^(m-16+L)*n))

theorem elige {m b L u : ℕ} (h : 44≤m) (q : 2≤b) (d : 2≤L)
    (g : u<2^L) (j : 4∣u) :
    ∃ v<2^(m-16+L), ∀ n, Zona m b (X m b L v n) ∧
      iterar m (X m b L v n)%2^L=u := by
  obtain ⟨a,_,e,c,f⟩ := rectangulo_pos
    (Nat.Coprime.pow L m (by decide : Nat.Coprime 2 3))
    (show 0<u+1 by omega) (by positivity : 0<3^m) g le_rfl
  have p : 2^(m-16)*(e+1)≤2^(m-16+L) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ c
  obtain ⟨v,t,r,_,w⟩ := rectangulo_pos
    (Nat.Coprime.pow b (m-16+L) (by decide : Nat.Coprime 3 2))
    (by decide : 0<1) (by positivity : 0<2^(m-16)*(e+1)) (show 0<3^b by positivity) p
  refine ⟨v,t,fun n=>?_⟩
  let z := e+1+2^L*(r+3^b*n)
  let x := X m b L v n
  have origen : x=RelojPar.origen 65535 b (v+2^(m-16+L)*n) := by
    unfold x X RelojPar.origen
    have e₁ : 3^b=3^2*3^(b-2) := by rw [←pow_add,Nat.add_sub_of_le q]
    rw [e₁];ring
  have u₁ : 1+3^b*(v+2^(m-16+L)*n)=2^(m-16)*z := by
    rw [mul_add,←add_assoc,w]
    unfold z
    rw [pow_add]
    ring
  have u₂ : x+1=2^m*z := by
    rw [origen,RelojPar.origen,show (2:ℕ)^m=2^16*2^(m-16) by rw [←pow_add,Nat.add_sub_of_le (by omega)],mul_assoc,←u₁]
    ring
  have eq := CodexBPosicionDeLaMitad.final u₂
  have u₃ : iterar m x=u+2^L*(a+3^m*(r+3^b*n)) := by
    have s : 3^m*(e+1)=u+1+2^L*a := by rw [f,mul_add,mul_one,add_comm]
    unfold z at eq
    rw [mul_add, s, mul_left_comm (3^m)] at eq
    rw [mul_add];omega
  have div : 4∣iterar m x := by
    rw [u₃]
    exact dvd_add j (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 d) _)
  exact ⟨⟨h,q,⟨_,origen⟩,⟨_,u₂⟩,div⟩,by
    change iterar m x%2^L=u
    rw [u₃,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g]⟩

end CodexBSubfamiliaConMitad
#print axioms CodexBSubfamiliaConMitad.elige
