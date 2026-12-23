import CodexBDosPotencias

/- Codex B · Cada intervalo de exponentes de longitud fija contiene
   una potencia de tres justo por debajo de una de dos. El ancho
   relativo se elige antes de fijar el intervalo. -/
namespace CodexBVentanaPotencias
open CodexBDosPotencias
variable {X Y A B a b i j k L w : ℕ}

theorem suficiente (p : 0<A) (l : A<B) : 2*A^A≤B^A := by
  have g (n : ℕ) : (A+n)*A^n≤A*B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right B ih)
      have f := Nat.mul_le_mul_left (A+n) (show A+1≤B by omega)
      rw [mul_right_comm _ (A^n),mul_right_comm _ (A^n)]
      exact Nat.mul_le_mul_right _ (by linarith only [f,Nat.zero_le n])
  apply Nat.le_of_mul_le_mul_left _ p
  rw [←mul_assoc,mul_two]
  exact g A

theorem salto (p : 0<A) (l : A<B) (u : X≤Y) (v : Y<2*X) :
    ∃ n<A, X*B^n≤Y*A^n ∧ Y*A^(n+1)<X*B^(n+1) := by
  have e : Y*A^A<X*B^A := by
    apply (Nat.mul_lt_mul_of_pos_right v (by positivity : 0<A^A)).trans_le
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (suficiente p l)
  have t : ∃ n, Y*A^n<X*B^n := ⟨_,e⟩
  have d := Nat.find_min' t e
  have h := Nat.find_spec t
  generalize f : Nat.find t=m at d h
  cases m with
  | zero => simp at h;omega
  | succ n =>
    exact ⟨n,by omega,le_of_not_gt (Nat.find_min t (by omega)),h⟩

theorem arriba (l : 3^a<2^b) (g : L*2^b<(L+1)*3^a) (w : ℕ) :
    ∃ n≤3^a, ∃ d, 3^(w+a*n)<2^d ∧ L*2^d<(L+1)*3^(w+a*n) := by
  let j := nivel w
  have e : 2^j≤3^w := Nat.pow_log_le_self _ (by positivity)
  have v : 3^w<2*2^j := by rw [←pow_succ'];exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨n,h,t,r⟩ := salto (by positivity) l e v
  refine ⟨n+1,h,j+b*(n+1),?_,?_⟩
  · rwa [pow_add,pow_add,pow_mul,pow_mul]
  rw [pow_add,pow_add,pow_mul,pow_mul,pow_succ,pow_succ]
  calc
    _ = L*2^b*(2^j*(2^b)^n) := by ring
    _ < (L+1)*3^a*(3^w*(3^a)^n) := Nat.mul_lt_mul_of_lt_of_le g t (by positivity)
    _ = _ := by ring

theorem abajo (l : 2^b<3^a) (g : L*3^a<(L+1)*2^b) (q : 0<w) :
    ∃ n≤2^b, ∃ d, 3^(w+a*n)<2^d ∧ L*2^d<(L+1)*3^(w+a*n) := by
  let j := nivel w
  have e : 2^j≤3^w := Nat.pow_log_le_self _ (by positivity)
  have v : 3^w<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have u : 2^(j+1)<2*3^w := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (e.lt_of_ne (distinta q j).symm) (by decide)
  obtain ⟨n,h,t,r⟩ := salto (by positivity) l v.le u
  refine ⟨n,h.le,j+1+b*n,?_,?_⟩
  · apply lt_of_le_of_ne _ (distinta (by omega) _)
    rwa [pow_add 3,pow_add 2 (j+1),pow_mul,pow_mul]
  rw [pow_add 3,pow_add 2 (j+1),pow_mul,pow_mul]
  rw [pow_succ,pow_succ] at r
  apply Nat.lt_of_mul_lt_mul_right (a:=2^b)
  calc
    _ = L*(2^(j+1)*((2^b)^n*2^b)) := by ring
    _ ≤ L*(3^w*((3^a)^n*3^a)) := Nat.mul_le_mul_left _ r.le
    _ = L*3^a*(3^w*(3^a)^n) := by ring
    _ < (L+1)*2^b*(3^w*(3^a)^n) := Nat.mul_lt_mul_of_pos_right g (by positivity)
    _ = _ := by ring

theorem ventana (h : 0<L) :
    ∃ K, ∀ w, 0<w → ∃ i≤K, ∃ d, 3^(w+i)<2^d ∧ L*2^d<(L+1)*3^(w+i) := by
  obtain ⟨a,b,_,_,p,q,v⟩ := cerca h
  refine ⟨a*(2^b+3^a),?_⟩
  intro w f
  rcases lt_or_gt_of_ne v with t|t
  · obtain ⟨n,l,g⟩ := arriba t q w
    exact ⟨a*n,Nat.mul_le_mul_left _ (by omega),g⟩
  obtain ⟨n,l,g⟩ := abajo t p f
  exact ⟨a*n,Nat.mul_le_mul_left _ (by omega),g⟩

end CodexBVentanaPotencias

#print axioms CodexBVentanaPotencias.salto
#print axioms CodexBVentanaPotencias.ventana
