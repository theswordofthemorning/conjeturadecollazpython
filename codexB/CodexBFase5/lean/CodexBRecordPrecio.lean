import CodexBDicotomia

/- Codex B · Un récord estricto de pendiente es un récord físico.
   Si el sitio es impar se prolonga por impares hasta una cima par.
   El récord vale también al levantar el origen en esos bits. -/
namespace CodexBRecordPrecio
open Filter Salidas Reinicios CodexBEntorno CodexBEntrada CodexBFila CodexBCima
open CodexBArbolCima CodexBPrimerExceso
variable {x y z i j k b C : ℕ}

def Mayor (x i j : ℕ) := 2^j*3^peso i x < 2^i*3^peso j x
def Record (x j : ℕ) := 0<j ∧ ∀ i<j, Mayor x i j
def Cima (x j : ℕ) := Record x j ∧ iterar j x%2=0

theorem supera (p : 0<x) (r : i≤j) (h : Mayor x i j) : iterar i x < iterar j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
  unfold Mayor at h
  rw [Cota.sumaPeso,pow_add,pow_add,mul_right_comm (2^i) (2^k),←mul_assoc (2^i) (3^_)] at h
  have m := Nat.lt_of_mul_lt_mul_left h
  rw [sumar]
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right m
    (BasesPadres.positivo i x p)).trans_le (BasesPadres.cota _ _))

theorem llega (p : 0<x) (u : Record x j) (e : iterar j x=b+1) : Llega b j x :=
  ⟨e,fun i l=>by have := supera p l.le (u.2 i l);omega⟩

theorem avanza (h : Record x j) (q : iterar j x%2=1) : Record x (j+1) := by
  have w : peso (j+1) x=peso j x+1 := by
    rw [Cota.sumaPeso]
    simp [peso,q]
  refine ⟨by omega,?_⟩
  intro i l
  unfold Mayor
  rw [w,pow_succ,pow_succ]
  rcases Nat.lt_or_eq_of_le (by omega : i≤j) with t|rfl
  · have u := h.2 i t
    unfold Mayor at u
    linarith only [u,Nat.zero_le (2^j*3^peso i x)]
  linarith only [show 0<2^i*3^peso i x by positivity]

theorem extiende (r : Sube y z) (h : Record x j) (e : iterar j x=y) :
    ∃ k, j≤k ∧ Record x k ∧ iterar k x=z := by
  induction r generalizing j with
  | aqui => exact ⟨j,le_rfl,h,e⟩
  | mas p _ ih =>
    obtain ⟨k,l,u,w⟩ := ih (avanza h (by rwa [e])) (by rw [CodexBVisita.paso,e])
    exact ⟨k,by omega,u,w⟩

theorem arbitraria (p : 0<x) (m : ¬Repite x) (N : ℕ) :
    ∃ j, Cima x j ∧ N < iterar j x := by
  let C := N+1
  obtain ⟨k,u⟩ := CodexBPrecioOrbita.sube p (fuga.mp m) C
  have a : ∃ i, 2^i*C<3^peso i x := ⟨k,u _ le_rfl⟩
  let j := Nat.find a
  have h : 2^j*C<3^peso j x := Nat.find_spec a
  have l : 0<j := by
    by_contra! v
    rw [show j=0 by omega] at h
    simp [C,peso] at h
  have r : Record x j := by
    refine ⟨l,?_⟩
    intro i g
    have t : 3^peso i x≤2^i*C := le_of_not_gt (Nat.find_min a g)
    exact (Nat.mul_le_mul_left (2^j) t).trans_lt (by
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left h (by positivity))
  obtain ⟨i,_,f,e⟩ := extiende (correcta (iterar j x)).1 r rfl
  have w : C < iterar j x := Nat.lt_of_mul_lt_mul_left
    ((h.trans_le (Nat.le_mul_of_pos_right _ p)).trans_le (BasesPadres.cota _ _))
  refine ⟨i,⟨f,by rw [e];exact (correcta _).2⟩,?_⟩
  rw [e]
  exact (Nat.lt_succ_self N).trans_le (w.le.trans (orden (correcta _).1))

theorem par (h : Cima x j) :
    ∀ᶠ d in cerca, Cima (x+d) j := by
  have v : ∀ᶠ d in cerca, iterar j (x+d)%2=0 := by
    refine (dos (j+1)).divide.mono ?_
    rintro _ ⟨t,rfl⟩
    rw [pow_succ,mul_assoc,(alzar _ _ _).1,mul_left_comm (3^_)]
    have := h.2
    omega
  refine ((finitos (j+1) (fun i _=>CodexBEntornoZona.mantiene_peso x i)).and v).mono ?_
  rintro d ⟨w,g⟩
  refine ⟨⟨h.1.1,?_⟩,g⟩
  intro i t
  unfold Mayor
  rw [w i (by omega),w j (by omega)]
  exact h.1.2 i t

end CodexBRecordPrecio

#print axioms CodexBRecordPrecio.supera
#print axioms CodexBRecordPrecio.arbitraria
#print axioms CodexBRecordPrecio.par
