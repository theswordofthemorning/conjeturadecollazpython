/- Caracterización exacta en veinte pasos. -/
import ExactaIzquierda
namespace ExactaIzquierda
open Salidas RaicesGrafo CribaIzquierda

theorem sinLado {n r t m : Nat} (s : vacia n r=true) (p : m<r+2^n*t) :
    ¬Lado m (iterar n (9*(r+2^n*t)+2)) := by
  rw [trasladado]
  simp only [vacia,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at s
  unfold Lado
  rcases s with ⟨g,h⟩|⟨⟨g,h⟩,e⟩
  · have w := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero g) t
    have z := Nat.mod_eq_zero_of_dvd w
    omega
  have z := Nat.mul_le_mul_right t g
  rw [Nat.mul_assoc] at z
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · have w := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero a) t
    have q := Nat.mod_eq_zero_of_dvd w
    omega
  have w := Nat.mul_le_mul_right t a
  rw [Nat.mul_assoc] at w
  omega

def Marca (k H : Nat) := ∃ i, 1≤i ∧ i≤H ∧ buena i (k%2^i)=true

theorem probar {n r d k i m : Nat} (s : uniforme d n r=true)
    (f : k%2^n=r) (p : m<k) (w : Lado m (iterar i (9*k+2))) (g : 1≤n)
    (u : n≤i) (v : i≤n+d) : Marca k i := by
  have no : ∀ {n r : Nat}, k%2^n=r → n≤i → vacia n r=true → n<i := by
    intro n r e l z
    by_cases j : n=i
    · subst i
      have h := sinLado (m:=m) (t:=k/2^n) z (by rw [← e,Nat.mod_add_div]; exact p)
      rw [← e,Nat.mod_add_div] at h
      exact False.elim (h w)
    omega
  induction d generalizing n r with
  | zero =>
    simp only [uniforme,Bool.or_eq_true] at s
    exact ⟨n,g,u,by rw [f]; exact s.resolve_right (fun h => by have := no f u h; omega)⟩
  | succ d ih =>
    simp only [uniforme,Bool.or_eq_true,Bool.and_eq_true] at s
    rcases s with e|⟨⟨a,b⟩,c⟩
    · exact ⟨n,g,u,by rw [f]; exact e⟩
    have e : k%2^(n+1)=r ∨ k%2^(n+1)=r+2^n := by
      rw [Nat.pow_succ,Nat.mod_mul,f]
      rcases Nat.mod_two_eq_zero_or_one (k/2^n) with z|z <;> simp [z]
    have h := no f u a
    rcases e with e|e
    · exact ih b e (by omega) (by omega) (by omega)
    · exact ih c e (by omega) (by omega) (by omega)

theorem exacta {k : Nat} (p : 0<k) :
    Visita k 20 ↔ k%9=2 ∨ Marca (k%2^20) 20 := by
  constructor
  · rintro ⟨m,i,u,v,g⟩
    by_cases t : i=0
    · subst i
      change Lado m (9*k+2) at g
      unfold Lado at g
      left
      omega
    have w : Marca k i := by
      rcases (show k%2^1=0 ∨ k%2^1=1 by omega) with e|e
      · exact probar par e u g (by decide) (by omega) v
      exact probar impar e u g (by decide) (by omega) v
    obtain ⟨j,a,b,c⟩ := w
    have l : j≤20 := by omega
    exact Or.inr ⟨j,a,l,by rw [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 l)]; exact c⟩
  rintro (u|⟨i,a,b,c⟩)
  · exact ⟨k/9,0,by omega,by decide,Or.inr (show 9*k+2=81*(k/9)+20 by omega)⟩
  rw [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 b)] at c
  simp only [buena,Bool.or_eq_true] at c
  have z : 0<k%2^i+2^i*(k/2^i) := by rw [Nat.mod_add_div]; exact p
  rcases c with h|h
  · obtain ⟨l,t,w⟩ := menor h z
    rw [Nat.mod_add_div] at t w
    exact ⟨l,i,t,b,Or.inl w⟩
  · obtain ⟨l,t,w⟩ := menor h z
    rw [Nat.mod_add_div] at t w
    exact ⟨l,i,t,b,Or.inr w⟩

theorem periodo {k : Nat} (p : 0<k) :
    Visita (k+9*2^20) 20 ↔ Visita k 20 := by
  rw [exacta (by omega),exacta p]
  rw [Nat.add_mul_mod_self_left,Nat.mul_comm 9,Nat.add_mul_mod_self_left]

#print axioms exacta
#print axioms periodo
end ExactaIzquierda
