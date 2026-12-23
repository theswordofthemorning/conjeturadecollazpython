import CodexBPadresAltos

/- Codex B · En el reloj C se controla cada punto intermedio,
   incluidos los pares que el atajo omite. -/
namespace CodexBTramosAltos
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBPadresAltos
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y z d i m n r : ℕ}

def Alto (x y d : ℕ) :=
  camino d x=y ∧ ∀ i, 0 < i → i≤d → x<camino i x

def Tope (x d m : ℕ) := ∀ i≤d, camino i x≤m

theorem une (p : Alto x y m) (q : Alto y z n) : Alto x z (m+n) := by
  refine ⟨by rw [camino_suma,p.1,q.1],?_⟩
  intro i l h
  by_cases e : i≤m
  · exact p.2 _ l e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  rw [camino_suma,p.1]
  have a := q.2 k (by omega) (by omega)
  by_cases g : m=0
  · have b := p.1
    rw [g,camino] at b
    rwa [b]
  exact (p.2 m (by omega) le_rfl).trans (by rw [p.1];exact a)

theorem junta_tope {b : ℕ} (p : camino m x=y) (g : Tope x m b) (h : Tope y n b) :
    Tope x (m+n) b := by
  intro i l
  by_cases e : i≤m
  · exact g _ e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  rw [camino_suma,p]
  exact h _ (by omega)

theorem aumenta {b c : ℕ} (g : Tope x d b) (l : b≤c) : Tope x d c :=
  fun i a=>(g i a).trans l

theorem clasica (l : 0 < i) (h : i≤d+peso d x) :
    ∃ j, 0<j ∧ j≤d ∧
      (camino i x=iterar j x ∨ camino i x=2*iterar j x) := by
  induction d generalizing i x with
  | zero => rw [peso] at h;omega
  | succ d ih =>
    have t : camino (1+x%2) x=T x := by
      have q := CodexBUveReal.atajo x 1
      simpa only [iterar,peso,add_zero] using q
    rw [peso] at h
    rcases lt_trichotomy i (1+x%2) with p|p|p
    · refine ⟨1,by decide,by omega,.inr ?_⟩
      rw [show i=1 by omega,camino_mas_uno,camino,iterar,iterar,paso_impar (by omega),
        T,ite_eq_right (by omega)]
      omega
    · exact ⟨1,by decide,by omega,.inl (by rw [p,t,iterar,iterar])⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p.le
    obtain ⟨j,u,v,g⟩ := ih (x:=T x) (i:=k) (by omega) (by omega)
    exact ⟨j+1,by omega,by omega,by rw [camino_suma,t,iterar];exact g⟩

theorem bruto (d x : ℕ) : iterar d x≤2^d*x := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih =>
    rw [iterar,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (by rw [T];split <;> omega))

theorem principio (h : Padre r) (t : ℕ) :
    Alto (P r t) (iterar 16 (P r t)) (16+peso 16 r) ∧
    Tope (P r t) (16+peso 16 r) (131072*P r t) ∧
    2*P r t < iterar 16 (P r t) := by
  obtain ⟨a,b⟩ := mayor (todas h) (CodexBTachaPadres.padres.2 _ h).1 t
  rw [←traslada t (r:=r) (i:=16) le_rfl]
  refine ⟨⟨CodexBUveReal.atajo _ _,?_⟩,?_,b⟩
  · intro i l u
    obtain ⟨j,e,f,g⟩ := clasica l u
    have := a j e f
    omega
  intro i u
  by_cases l : i=0
  · rw [l,camino];omega
  obtain ⟨j,e,f,g⟩ := clasica (Nat.pos_of_ne_zero l) u
  have v : iterar j (P r t)≤2^16*P r t := (bruto _ _).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) f))
  omega

end CodexBTramosAltos
#print axioms CodexBTramosAltos.une
#print axioms CodexBTramosAltos.clasica
#print axioms CodexBTramosAltos.principio
