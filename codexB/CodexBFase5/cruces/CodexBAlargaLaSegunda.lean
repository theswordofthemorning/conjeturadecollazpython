import CodexBDespuesDeLaV
import CodexBSubidaPar

/- Codex B · Se puede alargar la segunda racha sin gastar un solo
   trito adicional. Cada bit de duración consume un bit del padre. -/
namespace CodexBAlargaLaSegunda
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBRectasConUnaV (Lista X paso elige)
attribute [local irreducible] Salidas.T iterar peso
variable {m b a n v L : ℕ}
set_option maxHeartbeats 2500000

def salto (m b L : ℕ) := 2^(m-14+L)*3^(b-2)
def Y (m b L u t : ℕ) := 65535+589824*(u+salto m b L*t)

theorem escala (h : 44≤m) (q : 2≤b) :
    589824*paso m b=2^(m+2)*3^b := by
  have t : 2^(m+2)=2^16*2^(m-14) := by rw [←pow_add];congr 1;omega
  have f : 3^b=3^2*3^(b-2) := by rw [←pow_add,Nat.add_sub_of_le q]
  rw [paso,t,f];ring

theorem llegada (p : Lista m b (X m b a 0)) (n : ℕ) :
    iterar (m+2) (X m b a n) = iterar (m+2) (X m b a 0)+3^(m+b)*n := by
  have t : X m b a n = X m b a 0+2^(m+2)*(3^b*n) := by
    rw [X,X,mul_zero,add_zero,mul_add,←add_assoc,←mul_assoc,escala p.largo p.fondo,mul_assoc]
  rw [t,(alzar _ _ _).1,(CodexBDespuesDeLaV.cuatro p.impares p.pares).2,pow_add,mul_assoc]

theorem alarga (h : 44≤m) (q : 2≤b) (L : ℕ) :
    ∃ u<salto m b L, ∀ t,
      Lista m b (Y m b L u t) ∧ 2^L∣iterar (m+2) (Y m b L u t)+1 := by
  obtain ⟨a,g,H⟩ := elige h q
  let z := iterar (m+2) (X m b a 0)
  obtain ⟨v,f⟩ := CodexBSubidaPar.resuelve
    (Nat.Coprime.pow (m+b) L (by decide : Nat.Coprime 3 2)) (by positivity) (z+1)
  let r := v%2^L
  have l : r<2^L := Nat.mod_lt _ (by positivity)
  have m₁ : salto m b L=paso m b*2^L := by unfold salto paso;rw [pow_add];ring
  refine ⟨a+paso m b*r,?_,fun t=>?_⟩
  · rw [m₁]
    have w := Nat.mul_le_mul_left (paso m b) (show r+1≤2^L from l)
    rw [Nat.mul_succ] at w
    omega
  have E : Y m b L (a+paso m b*r) t = X m b a (r+2^L*t) := by
    rw [Y,X,m₁];ring
  rw [E,llegada (H 0)]
  refine ⟨H _,?_⟩
  have P : r+2^L*t ≡ v [MOD 2^L] := by
    rw [Nat.ModEq,Nat.add_mul_mod_self_left]
    exact Nat.mod_mod _ _
  rw [show z+3^(m+b)*(r+2^L*t)+1=z+1+3^(m+b)*(r+2^L*t) by ring]
  exact (((P.mul_left (3^(m+b))).add_left (z+1)).dvd_iff (dvd_refl _)).mpr f

end CodexBAlargaLaSegunda
#print axioms CodexBAlargaLaSegunda.escala
#print axioms CodexBAlargaLaSegunda.llegada
#print axioms CodexBAlargaLaSegunda.alarga
