/- La existencia de una fórmula directa en algún miembro de una
   progresión se decide en un único índice explícito del parámetro. -/
import OrigenVisita
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

def Potencial (n H p y : Nat) : Prop :=
  ∃ b j, 0<b ∧ Alcanza H p y b j ∧ (b<n ∨ 2^j*3^(p-peso j b)<9*2^H)

theorem llevaVisita {m n j H p y t : Nat} (mp : 0<m)
    (a : Alcanza H p y m j) (l : m+2^j*3^(p-peso j m)*t<n+9*2^H*t) :
    Listo (n+9*2^H*t) H p (y+3^p*t) := by
  obtain ⟨e,w,c⟩ := a
  refine ⟨m+2^j*3^(p-peso j m)*t,j,by omega,l,?_⟩
  unfold Alcanza
  rw [Nat.mul_assoc (2^j),(alzar j m _).1,(alzar j m _).2,e,
      ←Nat.mul_assoc (3^peso j m),←Nat.pow_add,Nat.add_sub_of_le w]
  exact ⟨rfl,w,c⟩

theorem subeListo {n H p y : Nat} (v : Listo n H p y) (t : Nat) :
    Listo (n+9*2^H*t) H p (y+3^p*t) := by
  obtain ⟨m,j,f,l,a⟩ := v
  have u := Nat.mul_le_mul_right t a.2.2
  exact llevaVisita f a (by omega)

theorem potencialDeListo {n H p y t : Nat} (pos : 0<y)
    (v : Listo (n+9*2^H*t) H p (y+3^p*t)) : Potencial n H p y := by
  obtain ⟨m,j,_,l,a,w,g⟩ := v
  obtain ⟨b,f,e,k⟩ := origenVisita a w
  have u : 0<b := by
    by_cases h : b=0
    · rw [h,ceroFijo] at f
      omega
    · omega
  refine ⟨b,j,u,⟨f,by omega,by rw [e]; exact g⟩,?_⟩
  rw [e]
  rcases Nat.eq_or_lt_of_le g with i|i
  · rw [i] at k
    exact Or.inl (by omega)
  · exact Or.inr i

theorem desdePotencial {n H p y t : Nat} (pos : 0<n)
    (v : Potencial n H p y) (lim : 8*y≤t) :
    Listo (n+9*2^H*t) H p (y+3^p*t) := by
  obtain ⟨m,j,mp,f,l⟩ := v
  apply llevaVisita mp f
  rcases l with b|b
  · have := Nat.mul_le_mul_right t f.2.2
    omega
  · have u : m≤2^j*y := by
      have g : ∀ i, m≤2^i*iterar i m := by
        intro i
        induction i with
        | zero => simp [iterar]
        | succ i ih =>
          rw [Nat.pow_succ,(AlturaVecinas.ultimo i _).1,Nat.mul_assoc]
          exact Nat.le_trans ih (Nat.mul_le_mul_left _ (by unfold T; split <;> omega))
      exact f.1 ▸ g j
    have c := Nat.mul_le_mul_right y (escalaOrden b)
    have d := Nat.mul_le_mul_left (9*2^H-2^j*3^(p-peso j m)) lim
    rw [Nat.mul_comm 8, Nat.mul_assoc] at c
    have z := Nat.le_trans u (Nat.le_trans c d)
    rw [Nat.sub_mul] at z
    have j1 := Nat.mul_le_mul_right t f.2.2
    omega

theorem testigoUnico {n H p y : Nat} (pn : 0<n) (py : 0<y) :
    (∃ t, Listo (n+9*2^H*t) H p (y+3^p*t)) ↔
     Listo (n+9*2^H*(8*y)) H p (y+3^p*(8*y)) := by
  constructor
  · rintro ⟨t,v⟩
    exact desdePotencial pn (potencialDeListo py v) (Nat.le_refl _)
  · exact fun v => ⟨_,v⟩

#print axioms subeListo
#print axioms potencialDeListo
#print axioms desdePotencial
#print axioms testigoUnico
end RamaImpar
