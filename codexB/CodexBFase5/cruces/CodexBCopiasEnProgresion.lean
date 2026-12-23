import CodexBHendidura44

/- Codex B · Cada positivo tiene compañeros mayores en cualquier
   progresión que lo contenga. Construcción directa de la reunión. -/
namespace CodexBCopiasEnProgresion
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar peso
variable {x m : ℕ}

theorem positivo (l : 0<x) (i : ℕ) : 0 < iterar i x := by
  induction i with
  | zero => rwa [iterar]
  | succ i ih =>
    rw [sumar,iterar,iterar,T]
    split <;> omega

theorem quita (x d : ℕ) : iterar d (2^d*x)=x := by
  induction d with
  | zero => rw [pow_zero,one_mul,iterar]
  | succ d ih =>
    rw [iterar,pow_succ',mul_assoc,show T (2*(2^d*x))=2^d*x by
      rw [T,ite_eq_left (by omega)];omega]
    exact ih

theorem copia (h : 0<m) (l : 0<x) (N : ℕ) :
    ∃ y>N, y ≡ x [MOD m] ∧ Identicos y x := by
  obtain ⟨b,q,r,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  have o : 0<q := Nat.pos_of_ne_zero (by intro a;rw [a,mul_zero] at h;omega)
  let v := iterar b x
  let w := 3^peso b x
  have s : 0<v := positivo l b
  have t : 0<w := by unfold w;positivity
  have u : Nat.Coprime 2 (w*q*3) :=
    (((by decide : Nat.Coprime 2 3).pow_right _).mul_right
      (Nat.coprime_two_left.mpr r)).mul_right (by decide)
  obtain ⟨k,a,d,e⟩ := CodexBHendidura44.escala (w*q*3) (by have : 0<w*q := Nat.mul_pos t o;omega) u N
  refine ⟨x+2^b*q*(3*v*k),?_,Nat.add_mul_mod_self_left _ _ _,?_⟩
  · have g : 1≤2^b*q*(3*v) := by change 0<2^b*q*(3*v);positivity
    have f := Nat.mul_le_mul_right k g
    rw [one_mul] at f
    rw [←mul_assoc (2^b*q)]
    omega
  have f : iterar b (x+2^b*q*(3*v*k))=2^d*v := by
    rw [mul_assoc (2^b), (alzar _ _ _).1,←e]
    unfold v w
    ring
  exact (CodexBIdentidad.shortcut _ _).mpr ⟨b+d,b,by rw [sumar,f,quita]⟩

end CodexBCopiasEnProgresion
#print axioms CodexBCopiasEnProgresion.copia
