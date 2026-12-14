/- Cota entera para un encuentro de x con R^d(x) antes de entrar bajo un umbral. -/
import SieteRelojes

namespace CosteDesfase
open SieteRelojes Salidas TresUnos

def W (x : Nat) := 4*x+1

theorem paso (x : Nat) : 2*W (T x) = 3^(x%2)*(W x+1) := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;>
    unfold W T <;> rw [h] <;> split <;> omega

theorem cotas (x n M : Nat) (h : ∀ k, k<n → M ≤ W (iterar k x)+1) :
    3^(peso n x)*W x ≤ 2^n*W (iterar n x) ∧
    M*(2^n*W (iterar n x)) ≤ M*(3^(peso n x)*W x)+n*(2^n*W (iterar n x)) := by
  induction n with
  | zero => simp [peso,iterar]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (fun k hk => h k (by omega))
    let z := iterar n x
    have hm : M ≤ W z+1 := h n (by omega)
    have he : 2^(n+1)*W (iterar (n+1) x) = 3^(z%2)*(2^n*(W z+1)) := by
      rw [sumar n 1,Nat.pow_succ,Nat.mul_assoc,iterar,iterar,paso,Nat.mul_left_comm]
    rw [he,InicioTernario.peso_suma n 1,peso,peso,Nat.zero_add,Nat.pow_add]
    change 3^(peso n x)*3^(z%2)*W x ≤ _ ∧ _ ≤ M*(3^(peso n x)*3^(z%2)*W x)+_
    change 3^(peso n x)*W x ≤ 2^n*W z at hl
    change M*(2^n*W z) ≤ M*(3^(peso n x)*W x)+n*(2^n*W z) at hu
    have h1 := Nat.mul_le_mul_left (3^(z%2)) hl
    have h2 := Nat.mul_le_mul_left (3^(z%2)) hu
    have h3 := Nat.mul_le_mul_left (3^(z%2)*2^n) hm
    have h4 : 0 ≤ n*(3^(z%2)*2^n) := Nat.zero_le _
    grind

theorem comparar {A B w C M i : Nat} (hw : 0<w) (hb : B*w ≤ C)
    (hu : M*C ≤ M*(A*w)+i*C) : M*B ≤ M*A+i*B := by
  apply Nat.le_of_mul_le_mul_right _ hw
  by_cases hi : i ≤ M
  · obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le hi
    have := Nat.mul_le_mul_left u hb
    subst M
    grind
  · have := Nat.mul_le_mul_right (B*w) (show M ≤ i by omega)
    grind

def coef (i j x : Nat) := 2^j*3^(peso i x)

theorem precio {x d i j M : Nat} (he : iterar i x=iterar j (destino x d))
    (hm : ∀ k, k<i → M ≤ W (iterar k x)+1)
    (hn : ∀ k, k<j → M ≤ W (iterar k (destino x d))+1) :
    let A := coef i j x
    let B := coef j i (destino x d)*9^d
    M*B ≤ M*A+i*B ∧ M*A ≤ M*B+j*A := by
  let y := destino x d
  let C := 2^j*(2^i*W (iterar i x))
  let A := coef i j x
  let B := coef j i y*9^d
  have hw : 0<W x := by unfold W; omega
  have hv : W y=9^d*W x := escala x d
  obtain ⟨ha,hb⟩ := cotas x i M hm
  obtain ⟨hc,hd⟩ := cotas y j M hn
  have h1 : A*W x ≤ C := by
    simpa only [A,coef,C,Nat.mul_assoc] using (Nat.mul_le_mul_left (2^j) ha)
  have h2 : M*C ≤ M*(A*W x)+i*C := by
    simpa only [A,coef,C,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      using (Nat.mul_le_mul_left (2^j) hb)
  have ht : C=2^i*(2^j*W (iterar j y)) := by
    unfold C
    rw [he, Nat.mul_left_comm]
  have h3 : B*W x ≤ C := by
    rw [ht]
    rw [hv] at hc
    simpa only [B,coef,Nat.mul_assoc] using (Nat.mul_le_mul_left (2^i) hc)
  have h4 : M*C ≤ M*(B*W x)+j*C := by
    rw [ht]
    rw [hv] at hd
    simpa only [B,coef,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      using (Nat.mul_le_mul_left (2^i) hd)
  exact ⟨comparar hw h3 h2, comparar hw h1 h4⟩

#print axioms precio


theorem escala_entera {a b M H : Nat}
    (h0 : H*(a+1)<M)
    (h1 : M*b ≤ M*a+H*b) (h2 : M*a ≤ M*b+H*a) : a=b := by
  by_cases hu : a < b
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    have hm : H ≤ M := Nat.le_trans (Nat.le_mul_of_pos_right H (show 0<a+1 by omega)) (Nat.le_of_lt h0)
    have := Nat.mul_le_mul_right t hm
    subst b
    grind
  by_cases hv : b < a
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ a by omega)
    subst a
    grind
  omega

theorem orientado {r a b M H : Nat} (h0 : H*(2^r+1)<M)
    (h1 : M*3^b ≤ M*(2^r*3^a)+H*3^b)
    (h2 : M*(2^r*3^a) ≤ M*3^b+H*(2^r*3^a)) :
    r=0 ∧ a=b := by
  have hp : 0<2^r := Nat.pow_pos (by decide)
  have hl : a≤b := by
    apply Nat.le_of_not_gt
    intro ht
    have hx : 3^b*3 ≤ 2^r*3^a := by
      rw [← Nat.pow_succ]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ht) (Nat.le_mul_of_pos_left _ hp)
    have hm : 2*H<M := Nat.lt_of_le_of_lt
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left H (by omega)) h0
    have hn := Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos hp
      (show 0<3^a from Nat.pow_pos (by decide)))
    have hs := Nat.mul_le_mul_left M hx
    grind
  obtain ⟨v,he⟩ := Nat.exists_eq_add_of_le hl
  subst b
  rw [Nat.pow_add] at h1 h2
  have ht : 2^r=3^v := by
    apply escala_entera h0
    · apply Nat.le_of_mul_le_mul_right _ (show 0<3^a from Nat.pow_pos (by decide))
      simpa only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h1
    · apply Nat.le_of_mul_le_mul_right _ (show 0<3^a from Nat.pow_pos (by decide))
      simpa only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h2
  have hr : r=0 := by
    cases r with
    | zero => rfl
    | succ r =>
      have hod : 3^v%2=1 := by rw [Nat.pow_mod]; simp
      rw [Nat.pow_succ] at ht
      omega
  rw [hr,Nat.pow_zero] at ht
  have hv : v=0 := (Nat.pow_right_inj (show 1<3 by decide)).mp ht.symm
  omega


theorem separar {i j a b M H : Nat} (hi : i≤j) (h0 : H*(2^(j-i)+1)<M)
    (h1 : M*(2^i*3^b) ≤ M*(2^j*3^a)+H*(2^i*3^b))
    (h2 : M*(2^j*3^a) ≤ M*(2^i*3^b)+H*(2^j*3^a)) :
    i=j ∧ a=b := by
  have he : 2^j = 2^i*2^(j-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le hi]
  rw [he] at h1 h2
  have hp : 0<2^i := Nat.pow_pos (by decide)
  suffices hr : j-i=0 ∧ a=b by omega
  apply orientado h0
  · apply Nat.le_of_mul_le_mul_left _ hp
    simpa only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h1
  · apply Nat.le_of_mul_le_mul_left _ hp
    simpa only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h2

theorem rigidez {x d i j M : Nat} (he : iterar i x=iterar j (destino x d))
    (hm : ∀ k, k<i → M ≤ W (iterar k x)+1)
    (hn : ∀ k, k<j → M ≤ W (iterar k (destino x d))+1)
    (h0 : max i j*(2^((i-j)+(j-i))+1)<M) :
    i=j ∧ peso i x=peso j (destino x d)+2*d := by
  obtain ⟨h1,h2⟩ := precio he hm hn
  have h3 := Nat.le_trans h1 (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show i≤max i j by omega)) _)
  have h4 := Nat.le_trans h2 (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show j≤max i j by omega)) _)
  unfold coef at h3 h4
  rw [show 9=3^2 by decide,← Nat.pow_mul,Nat.mul_assoc (2^i),← Nat.pow_add] at h3 h4
  rcases Nat.le_total i j with hi|hj
  · rw [Nat.sub_eq_zero_of_le hi,Nat.zero_add] at h0
    exact separar hi h0 h3 h4
  · rw [Nat.sub_eq_zero_of_le hj,Nat.add_zero] at h0
    obtain ⟨ha,hb⟩ := separar hj h0 h4 h3
    exact ⟨ha.symm,hb.symm⟩

#print axioms rigidez
end CosteDesfase
