import CodexBRecortarLosTritos
import CodexBMonotoniaDeRelojes

/- Codex B · Qué destinos alcanza cada residuo aun por debajo del
   peso de cobertura. La necesidad no tiene condición temporal.
   La suficiencia es uniforme en el destino y el origen. -/
namespace CodexBDestinosDeUnResiduo
open Salidas (iterar)
open Reinicios (peso)
open CodexBImagenExacta (imagen)
open CodexBSemillaDeProgresion (B C inicio cota)
open CodexBSumasDeImpares (Forma)
open CodexBSuficienciaDeLasSumas (construye)
attribute [local irreducible] Salidas.T iterar peso
variable {K d h q L z a : ℕ}
set_option maxHeartbeats 1600000

def hay (d h q a K L z : ℕ) :=
  ∃ S, Forma (K-peso d a) S ∧
    3^(K-peso d a)*iterar d a+S ≡ 2^L*z [MOD C K h q]

def tiempo (K h q L : ℕ) :=
  K*(C K h q).totient≤L ∧ C K h q+3^K*2^(K*(C K h q).totient)≤2^L

theorem tarde (K h q : ℕ) : ∃ n, ∀ L≥n, tiempo K h q L := by
  let u := K*(C K h q).totient
  let E := C K h q+3^K*2^u
  refine ⟨u+E,fun L t=>⟨show u≤L by omega, ?_⟩⟩
  exact (show E≤L by omega).trans (Nat.lt_pow_self (by decide)).le

theorem obliga (b : z∈imagen a (B d h q) (d+L) K) :
    peso d a≤K ∧ hay d h q a K L z := by
  obtain ⟨x,_,m,p,e⟩ := b
  exact CodexBPesoNecesario.corta m p e

theorem basta (l : 0<q) (o : Nat.Coprime 2 q)
    (f : a<B d h q) (g : peso d a≤K) (t : tiempo K h q L) (v : z%3≠0)
    (p : hay d h q a K L z) : z∈imagen a (B d h q) (d+L) K := by
  let r := K-peso d a
  have w : peso d a+r=K := by unfold r;omega
  have m : 0<C K h q := by unfold C;positivity
  have c : Nat.Coprime 2 (C K h q) :=
    ((by decide : Nat.Coprime 2 3).pow_right _).mul_right o
  obtain ⟨A,h₁,h₂⟩ := p
  obtain ⟨S,s₁,s₂,s₃⟩ := CodexBOrdenarImpares.ordena m c h₁
  have k := Nat.mul_le_mul_right (C K h q).totient (show r≤K by unfold r;omega)
  refine construye (inicio f) w v (S:=S) (fun _ b=>s₃ _ (k.trans (t.1.trans b)))
    ((s₁.add_left _).trans h₂) ?_
  have y := Nat.mul_lt_mul_of_pos_left (cota (inicio f)) (by positivity : 0<3^r)
  have e : 3^r*C (peso d a) h q=C K h q := by
    unfold C;rw [←mul_assoc,←pow_add,show r+(peso d a+h)=K+h by omega]
  rw [e] at y
  have z₁ := s₂.trans_le (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (show r≤K by unfold r;omega))
    (Nat.pow_le_pow_right (by decide) k))
  exact (Nat.add_le_add y.le z₁.le).trans (t.2.trans
    (Nat.le_mul_of_pos_right _ (show 0<z by omega)))

theorem exacto (l : 0<q) (o : Nat.Coprime 2 q) (f : a<B d h q)
    (t : tiempo K h q L) (v : z%3≠0) :
    z∈imagen a (B d h q) (d+L) K ↔ peso d a≤K ∧ hay d h q a K L z :=
  ⟨obliga,fun ⟨m,p⟩=>basta l o f m t v p⟩

end CodexBDestinosDeUnResiduo
#print axioms CodexBDestinosDeUnResiduo.tarde
#print axioms CodexBDestinosDeUnResiduo.obliga
#print axioms CodexBDestinosDeUnResiduo.basta
#print axioms CodexBDestinosDeUnResiduo.exacto
