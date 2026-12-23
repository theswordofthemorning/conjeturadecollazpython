import CodexBResiduoTrazo

/- Codex B · Cada residuo binario y ternario tiene un origen que
   llega a todo destino no divisible por tres, con un peso común y
   un mismo plazo. Ambos se eligen antes de conocer el destino. -/
namespace CodexBRelojMixto
open Salidas Reinicios CodexBTrazo CodexBResiduoTrazo CodexBVentanaTernaria
variable {x y d r k J K p w i n a b : ℕ}

theorem cuatro (g : y%3≠0) : ∃ x, x%3≠0 ∧ Trazo 4 1 x y := by
  have h : ∃ i<4, (16*y-2^i)%3=0 ∧ (16*y-2^i)%9≠0 := by
    rcases (show y%3=1 ∨ y%3=2 by omega) with t|t
    · by_cases u : (16*y-1)%9=0
      · exact ⟨2,by decide,by norm_num;omega⟩
      exact ⟨0,by decide,by norm_num;omega⟩
    by_cases u : (16*y-2)%9=0
    · exact ⟨3,by decide,by norm_num;omega⟩
    exact ⟨1,by decide,by norm_num;omega⟩
  obtain ⟨i,l,f,m⟩ := h
  have := Nat.pow_lt_pow_right (by decide : 1<2) l
  norm_num at this
  exact ⟨(16*y-2^i)/3,by omega,construye l (by norm_num;omega)⟩

theorem agrega (g : y%3≠0) (n : ℕ) : ∃ x, x%3≠0 ∧ Trazo (4*n) n x y := by
  induction n with
  | zero => exact ⟨y,g,rfl,rfl⟩
  | succ n h =>
    obtain ⟨u,q,t⟩ := h
    obtain ⟨v,f,l⟩ := cuatro q
    rw [show 4*(n+1)=4+4*n by omega,add_comm n 1]
    exact ⟨v,f,junta l t⟩

theorem admite (l : r<modulo J K) (u : largo (K+peso J r)+4*n≤d) :
    Todos J K r (J+d) (peso J r+1+n) := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le u
  rw [show J+d=J+(largo (K+peso J r)+a)+4*n by omega]
  intro y g
  obtain ⟨z,h,t⟩ := agrega g n
  obtain ⟨x,p,f,v⟩ := (paso_unico l).mpr (Nat.le_add_right _ a) z h
  exact ⟨x,p,f,junta v t⟩

theorem espacio (k p n : ℕ) : largo (k+p)+4*n≤largo (k+(p+n)) := by
  induction n with
  | zero => simp
  | succ n h =>
    have r : 2≤largo (k+(p+n)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [show k+(p+(n+1))=k+(p+n)+1 by omega,
      show largo (k+(p+n)+1)=largo (k+(p+n))*3 by unfold largo;ring]
    omega

theorem comun (l : r<modulo J K) (u : largo (K+J)+4*n≤d) :
    Todos J K r (J+d) (J+1+n) := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (cota J r)
  have f := espacio K (peso J r) a
  rw [←e] at f
  rw [show J+1+n=peso J r+1+(a+n) by omega]
  exact admite l (by omega)

def Universal (J K d w : ℕ) := ∀ r<modulo J K, Todos J K r d w

theorem suficiente (u : J+largo (K+J)+4*n≤d) : Universal J K d (J+1+n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show J≤d by omega)
  exact fun _ t=>comun t (by omega)

end CodexBRelojMixto

#print axioms CodexBRelojMixto.cuatro
#print axioms CodexBRelojMixto.admite
#print axioms CodexBRelojMixto.comun
#print axioms CodexBRelojMixto.suficiente

