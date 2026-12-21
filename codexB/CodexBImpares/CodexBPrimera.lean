import CodexBPase

/- Codex B. El presupuesto de pares limita los impares de la primera
   llegada a 1 por F. Separa el tramo analítico del recuento finito. -/
namespace CodexBPrimera
open UltimoImpar
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

def admite (q s u : Nat) : Prop :=
  ∀ n, primera n u → n≤(imp n u).length+s → (imp n u).length<q

def frontera (q s : Nat) : Prop := ∀ u, admite q s u

def parcial (q s B : Nat) : Prop := ∀ u, u<B → admite q s u

def cola (q s B : Nat) : Prop := 2^(6*(q+s))*(2*q+1)<3^(6*q)*B^6

theorem sube {q s B : Nat} (h : cola q s B) : cola (q+1) s B := by
  unfold cola at *
  have e : 64*(2*(q+1)+1) ≤ 729*(2*q+1) := by omega
  rw [show 6*(q+1+s)=6+6*(q+s) by omega,show 6*(q+1)=6+6*q by omega,
      Nat.pow_add,Nat.pow_add,Nat.mul_assoc 729]
  have t:=Nat.mul_lt_mul_of_pos_left h (by decide : 0<729)
  refine Nat.lt_of_le_of_lt ?_ t
  rw [Nat.mul_assoc,Nat.mul_left_comm 64,Nat.mul_left_comm 729]
  exact Nat.mul_le_mul_left _ e

theorem completo {q s B : Nat} (h : cola q s B) (a : parcial q s B) :
    frontera q s := by
  intro u n i c
  rcases Nat.lt_or_ge u B with b|b
  · exact a u b n i c
  let p:=(imp n u).length
  change p<q
  by_contra! g
  have t : cola p s B := by
    have l : ∀ m, cola (q+m) s B := by
      intro m
      induction m with
      | zero => exact h
      | succ m ih => exact sube ih
    simpa [Nat.add_sub_of_le g] using l (p-q)
  have z:=Nat.le_trans
    (Nat.mul_le_mul_left (3^(6*p)) (Nat.pow_le_pow_left b 6)) (precio i)
  have e:=Nat.le_trans z (Nat.mul_le_mul_right (2*p+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 6 c)))
  exact Nat.not_lt_of_ge e t

theorem dos {q s : Nat} (a : 0<q) (g : supera q s) : frontera q s := by
  apply completo (B:=2) g
  intro u h n r _
  cases n with
  | zero => exact a
  | succ n => have e : 1<u:=r.2 0 (by omega);omega

theorem primera263 : frontera 263 153 :=
  dos (by decide) UltimoImpar.numero.1

theorem primera219 (c : parcial 219 153 85904192) : frontera 219 153 := by
  apply completo _ c
  unfold cola
  decide +kernel

theorem corte219 : ¬ frontera 218 153 := by
  intro h
  have t:=h 49577733 371
  have f : seguir 371 49577733=1 ∧ seguir 370 49577733=2 ∧
      (imp 371 49577733).length=218 := by decide +kernel
  have p : primera 371 49577733 := by
    refine ⟨f.1,?_⟩
    intro i hi
    have a:=sumarF i (370-i) 49577733
    rw [Nat.add_sub_of_le (by omega : i≤370),f.2.1] at a
    by_contra! k
    have z : ∀ n,seguir n 0=0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    rcases (show seguir i 49577733=0 ∨ seguir i 49577733=1 by omega) with b|b
    · rw [b,z] at a;omega
    rw [b,fijo] at a;omega
  have b:=t p (by rw [f.2.2])
  rw [f.2.2] at b
  omega

theorem ciclico {u d n : Nat} (a : seguir d u=u) (b : 0<d) (h : primera n u) : u=1 := by
  by_cases v : n=0
  · subst n;exact h.1
  by_cases l : n≤d
  · have f:=sumarF n (d-n) u
    rw [Nat.add_sub_of_le l,a,h.1,fijo] at f
    exact f
  have f:=sumarF d (n-d) u
  rw [Nat.add_sub_of_le (by omega : d≤n),h.1,a] at f
  have w:=h.2 (n-d) (by omega)
  omega

def prueba : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => false
  | n+1,q,s,u =>
    if u≤1 then decide (0<q)
    else if u=5 ∨ u=17 then true
    else if u%2=0 then if s=0 then true else prueba n q (s-1) (F u)
    else prueba n (q-1) s (F u)

theorem valido {t q s u : Nat} (h : prueba t q s u=true) : admite q s u := by
  induction t generalizing q s u with
  | zero => simp [prueba] at h
  | succ t ih =>
    intro n a c
    rw [prueba] at h
    cases n with
    | zero =>
      have b : u=1:=a.1
      simpa [b,imp] using h
    | succ n =>
      have b : 1<u:=a.2 0 (by omega)
      have r : primera n (F u) := by
        refine ⟨a.1,?_⟩
        intro i g; exact a.2 (i+1) (by omega)
      rw [ite_eq_right (by omega : ¬u≤1)] at h
      by_cases k : u=5 ∨ u=17
      · rcases k with rfl|rfl
        · have :=ciclico (d:=3) (by decide +kernel) (by decide) a;omega
        · have :=ciclico (d:=11) (by decide +kernel) (by decide) a;omega
      rw [ite_eq_right k] at h
      rw [imp] at c ⊢
      by_cases e : u%2=0
      · rw [ite_eq_left e] at h c ⊢
        have l:=ReflejoUnos.longitud n (F u)
        rw [ite_eq_right (by omega : s≠0)] at h
        exact ih h n r (by omega)
      rw [ite_eq_right e] at h c ⊢
      rw [List.length_cons] at c ⊢
      have l:=ih h n r (by omega)
      omega

theorem finito {t q s B : Nat} (h : ∀ u : Fin B, prueba t q s u.val=true) :
    parcial q s B := by
  intro u l
  exact valido (h ⟨u,l⟩)

theorem seis : frontera 6 9 := by
  apply completo (B:=69)
  · unfold cola;decide +kernel
  apply finito (t:=26)
  decide +kernel

#print axioms primera263
#print axioms primera219
#print axioms corte219
#print axioms seis
end CodexBPrimera
