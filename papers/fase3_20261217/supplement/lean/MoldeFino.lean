/- Forma de las preimágenes de una racha impar. Se controla el error por
   el número de pasos pares, con una lista corta para los primeros. -/
import PlazoDerecha
namespace MoldeFino
open Salidas TresUnos EntradaDirecta RachaDerecha

def Breve (w m : Nat) : Prop :=
  (w=0 ∧ m=1) ∨ (w=1 ∧ m=2) ∨ (w=2 ∧ (m=3 ∨ m=4)) ∨
  (w=3 ∧ (m=6 ∨ m=8)) ∨ (w=4 ∧ (m=11 ∨ m=12 ∨ m=16)) ∨
  (w=5 ∧ (m=15 ∨ m=22 ∨ m=24 ∨ m=32)) ∨ 6≤w

instance (w m : Nat) : Decidable (Breve w m) := by unfold Breve; infer_instance

def Fino (w m : Nat) := 0<m ∧ m≤2^w ∧ Breve w m ∧ (0<w → 2≤m)

theorem pasos {w m : Nat} (b : Breve w m) (l : m≤2^w) :
    Breve (w+1) (2*m) ∧ ((2*m+1)%3=0 → Breve w ((2*m+1)/3)) := by
  by_cases h : 6≤w
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))),
        fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩
  have p : ∀ a ∈ List.range 6, ∀ b ∈ List.range 33, Breve a b →
      Breve (a+1) (2*b) ∧ ((2*b+1)%3=0 → Breve a ((2*b+1)/3)) := by decide +kernel
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show w≤5 by omega)
  exact p w (List.mem_range.mpr (by omega)) m (List.mem_range.mpr (by omega)) b

theorem patron {i a v : Nat} (h : iterar i a+1=3^i*v) :
    ∃ w m, Fino w m ∧ a+m=3^w*(2^i*v) := by
  induction i generalizing a v with
  | zero =>
    simp only [iterar,Nat.pow_zero,Nat.one_mul] at h
    exact ⟨0,1,⟨by decide,by decide,by decide,by decide⟩,by simpa using h⟩
  | succ i ih =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc] at h
    obtain ⟨w,m,⟨g,l,b,r⟩,p⟩ := ih h
    rw [Nat.mul_left_comm (2^i), Nat.mul_left_comm (3^w)] at p
    rw [Nat.pow_succ',Nat.mul_assoc]
    unfold T at p
    split at p
    · refine ⟨w+1,2*m,⟨by omega,by rw [Nat.pow_succ]; omega,(pasos b l).1,by omega⟩,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^w) 2]; omega
    · refine ⟨w,(2*m+1)/3,⟨by omega,by omega,(pasos b l).2 (by omega),by intro t; have := r t; omega⟩,?_⟩
      rw [Nat.mul_left_comm (3^w) 2]; omega

theorem producto {w m : Nat} (h : Fino w m) : m≤3^w :=
  Nat.le_trans h.2.1 (Nat.pow_le_pow_left (by decide) _)

theorem bajo {k A d C w : Nat} (g : 0<k) (a : Sitio k A) (c : C+1≤21*3^w)
    (t : 60≤C) (no : C≠80) (u : d≤28) (e : iterar d A=C+3^(w+4)*k) :
    w+4≤peso d A := by
  apply Nat.le_of_not_lt
  intro p
  let q := 3^(w+4-peso d A)*k
  have r : 3^(peso d A)*q=3^(w+4)*k := by
    unfold q
    rw [← Nat.mul_assoc,Nat.mul_comm (3^(peso d A)),Nat.pow_sub_mul_pow _ (by omega)]
  obtain ⟨b,h,f,j,mismo⟩ := quitar (by omega : 0<C) (show iterar d A=C+3^(peso d A)*q by omega)
  rw [Nat.pow_add 3 w, Nat.mul_assoc,show 3^4=81 by decide] at r
  have cmp := Nat.mul_le_mul_right q (Nat.le_trans (techo d b)
    (Nat.mul_le_mul_left _ (show iterar d b+1≤21*3^w by omega)))
  rw [Nat.mul_right_comm (3^(peso d b))] at cmp
  rw [mismo,r,Nat.mul_comm 21,Nat.mul_left_comm (2^d),
    Nat.mul_assoc (3^w),Nat.mul_assoc (3^w),Nat.mul_assoc (2^d),Nat.mul_left_comm (2^d) 21] at cmp
  have y := Nat.le_of_mul_le_mul_left cmp (Nat.pow_pos (by decide))
  have lt : A<81*k := by rcases a with ⟨i,v,w⟩|⟨i,v,w⟩ <;> omega
  have z : b<20 := by
    by_cases x : 21≤b+1
    · have := Nat.mul_le_mul_left (81*k) x; omega
    · omega
  have bnd : ∀ b ∈ List.range 20, ∀ d ∈ List.range 29, iterar d b<60 ∨ iterar d b=80 := by decide +kernel
  have := bnd b (List.mem_range.mpr z) d (List.mem_range.mpr (by omega))
  omega

#print axioms patron
#print axioms bajo
end MoldeFino
