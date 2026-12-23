import CodexBEnsayoDeCorte

/- Codex B · La comprobación de un prefijo vale en su progresión
   completa. Sólo se necesita que las pendientes de prefijo superen
   el límite de entrada, actualizado al consumir cada paso. -/
namespace CodexBPasoPermitido
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBTablaDeCortes CodexBEnsayoDeCorte
attribute [local irreducible] T iterar peso marca
variable {d x y z m b n i : ℕ}

theorem marca_todos (h : completo z m=true) (n : ℕ) : marca ((z+m*n)%2187)=true := by
  unfold completo at h
  split at h
  · rename_i p
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero p
    rwa [mul_assoc,Nat.add_mul_mod_self_left]
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  let k := 2187/m
  have a : m*k=2187 := h.1
  have g : 0<k := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,mul_zero] at a
    omega
  have t := List.all_eq_true.mp h.2 (n%k) (List.mem_range.mpr (Nat.mod_lt _ g))
  have f : z+m*n=z+m*(n%k)+2187*(n/k) := by
    calc
      _ = z+m*(n%k+k*(n/k)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [mul_add m,←mul_assoc m k,a,add_assoc]
  rwa [f,Nat.add_mul_mod_self_left]

theorem todos (p : prueba z m=true) (n : ℕ) : permite (z+2*m*n) := by
  rw [prueba,Bool.or_eq_true,decide_eq_true_eq] at p
  rcases p with p|p
  · left
    rw [mul_assoc]
    omega
  right
  rw [mul_comm 2 m,mul_assoc]
  exact marca_todos p _

theorem siguiente (v m n : ℕ) :
    T (v+2*m*n)=T v+(m*3^(v%2))*n := by
  have l := (alzar 1 v (m*n)).1
  simp only [iterar,peso,pow_one,add_zero] at l
  rw [mul_assoc,l]
  ring

def alto (d x m b : ℕ) := ∀ j, 0<j → j≤d → b*2^j<m*3^peso j x

theorem cola (a : alto (d+1) x m b) :
    2*b<m*3^(x%2) ∧ alto d (T x) (m*3^(x%2)) (2*b) := by
  constructor
  · simpa only [peso,pow_one,add_zero,mul_comm b 2] using a 1 (by decide) (by omega)
  intro j l h
  have e := a (j+1) (by omega) (by omega)
  rw [peso,pow_add 3,pow_succ' 2 j,←mul_assoc,←mul_assoc,mul_comm b 2] at e
  exact e

theorem avance (a : alto d (z+m*n) m b) (h : prefijo d z m b=true) (l : i≤d) :
    permite (iterar i (z+m*n)) := by
  induction d generalizing z m n b i with
  | zero =>
    rw [show i=0 by omega,iterar]
    exact Or.inr (marca_todos h n)
  | succ d ih =>
    rw [prefijo,Bool.and_eq_true] at h
    let v := z+m*(n%2)
    have f : z+m*n=v+2*m*(n/2) := by
      unfold v
      calc
        _ = z+m*(n%2+2*(n/2)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [f] at a ⊢
    obtain ⟨u,g⟩ := cola a
    have t : (v+2*m*(n/2))%2=v%2 := by rw [mul_assoc,Nat.add_mul_mod_self_left]
    rw [t] at u g
    have c : (if 2*b<m*3^(v%2) then
        prueba v m && prefijo d (T v) (m*3^(v%2)) (2*b) else true)=true := by
      rcases Nat.mod_two_eq_zero_or_one n with p|p
      · rw [show v=z by rw [show v=z+m*(n%2) from rfl,p,mul_zero,add_zero]]
        exact h.1
      rw [show v=z+m by rw [show v=z+m*(n%2) from rfl,p,mul_one]]
      exact h.2
    rw [ite_eq_left u,Bool.and_eq_true] at c
    cases i with
    | zero =>
      rw [iterar]
      exact todos c.1 _
    | succ i =>
      rw [iterar,siguiente]
      rw [siguiente] at g
      exact ih g c.2 (by omega)

end CodexBPasoPermitido
#print axioms CodexBPasoPermitido.marca_todos
#print axioms CodexBPasoPermitido.siguiente
#print axioms CodexBPasoPermitido.avance
