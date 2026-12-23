import CodexBImagenExacta

/- Codex B · Para saber qué plazos suficientemente grandes funcionan,
   se pueden olvidar el orden y las cotas de las posiciones impares.
   El orden se recuperará sin cambiar el resto de la suma. -/
namespace CodexBSumasDeImpares
open Salidas (T iterar sumar)
open Reinicios (peso)
attribute [local irreducible] T iterar peso
variable {x y z C A M k r i j N : ℕ}
set_option maxHeartbeats 1350000

inductive Forma : ℕ → ℕ → Prop
  | cero : Forma 0 0
  | paso {k A : ℕ} (p : Forma k A) (j : ℕ) : Forma (k+1) (3*A+2^j)

def Cubre (r M : ℕ) := ∀ z, z%3≠0 → ∃ A, Forma r A ∧ A ≡ z [MOD M]

theorem prefija (p : Forma k A) (j : ℕ) : Forma (k+1) (A+3^k*2^j) := by
  induction p with
  | cero => simpa using Forma.paso Forma.cero j
  | @paso k c t ih w =>
    rw [show 3*c+2^ih+3^(k+1)*2^j=3*(c+3^k*2^j)+2^ih by rw [pow_succ];ring]
    exact Forma.paso w ih

theorem desplaza (p : Forma k A) (j : ℕ) : Forma k (2^j*A) := by
  induction p with
  | cero => rw [mul_zero];exact .cero
  | @paso k c t i h =>
    rw [show 2^j*(3*c+2^i)=3*(2^j*c)+2^(j+i) by rw [pow_add];ring]
    exact .paso h _

theorem unidad (p : Forma (k+1) A) : A%3≠0 := by
  cases p with
  | paso _ j =>
    have u := CodexBPasoTernario.unidad 1 (by decide) j
    rw [mul_one] at u
    omega

theorem formula (N x : ℕ) :
    ∃ A, Forma (peso N x) A ∧ 3^peso N x*x+A=2^N*iterar N x := by
  induction N with
  | zero => exact ⟨0,by rw [peso];exact .cero,by simp [peso,iterar]⟩
  | succ N ih =>
    obtain ⟨A,t,g⟩ := ih
    let z := iterar N x
    rw [Cota.sumaPeso,peso,peso,add_zero,CodexBVisita.paso]
    by_cases e : z%2=0
    · have q : 2*T z=z := by unfold T;rw [ite_eq_left e];omega
      rw [show iterar N x%2=0 from e,Nat.add_zero,pow_succ 2,mul_assoc (2^N),q]
      exact ⟨_,t,g⟩
    have r : 2*T z=3*z+1 := by rw [T,ite_eq_right e];omega
    rw [show iterar N x%2=1 by unfold z at e;omega,pow_succ 2,mul_assoc (2^N),r]
    refine ⟨_,Forma.paso t N,?_⟩
    change 3^(peso N x+1)*x+(3*A+2^N)=2^N*(3*iterar N x+1)
    calc
      _=3*(3^peso N x*x+A)+2^N := by rw [pow_succ];ring
      _=_ := by rw [g];ring

theorem mas (l : 0<M) (t : 0<r) (p : Cubre r M) : Cubre (r+1) M := by
  intro z u
  have a : 3^r≤3^r*M := Nat.le_mul_of_pos_right _ l
  have b : 3∣3^r := dvd_pow_self _ t.ne'
  have d : (z+M*3^r-3^r)%3≠0 := by
    rw [mul_comm M]
    obtain ⟨v,f⟩ := b
    rw [f,mul_assoc] at a ⊢
    omega
  obtain ⟨A,g,e⟩ := p _ d
  refine ⟨_,prefija g 0,?_⟩
  rw [pow_zero,mul_one]
  have v := e.add_right (3^r)
  rw [Nat.sub_add_cancel (by rw [mul_comm M];omega : 3^r≤z+M*3^r)] at v
  exact v.trans (Nat.add_mul_mod_self_left _ _ _)

theorem eleva (l : 0<M) (t : 0<r) (p : Cubre r M) (e : r≤k) : Cubre k M := by
  induction k,e using Nat.le_induction with
  | base => exact p
  | succ k h v => exact mas l (by omega) v

end CodexBSumasDeImpares
#print axioms CodexBSumasDeImpares.prefija
#print axioms CodexBSumasDeImpares.desplaza
#print axioms CodexBSumasDeImpares.unidad
#print axioms CodexBSumasDeImpares.formula
#print axioms CodexBSumasDeImpares.mas
#print axioms CodexBSumasDeImpares.eleva
