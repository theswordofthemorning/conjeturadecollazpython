import CodexBDosPosiciones

/- Codex B · Certificado de cobertura. Un par (i,j) al principio
   de un arco cubre d-j posiciones consecutivas del ciclo. -/
namespace CodexBArco
open CodexBCubreReloj CodexBVentanaTernaria CodexBDosPosiciones
variable {k d a b i j c : ℕ} {s : List (ℕ × ℕ)}

def eleva (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,x,e => x^e%m
  | n+1,x,e => (x^(e%64)%m * eleva m n (x^64%m) (e/64))%m

theorem correcto (m n x e : ℕ) : eleva m n x e=x^e%m := by
  induction n generalizing x e with
  | zero => rfl
  | succ n h =>
    rw [eleva,h,←Nat.pow_mod,←Nat.mul_mod,←pow_mul,←pow_add,Nat.mod_add_div]

def llave (m a i j : ℕ) :=
  decide ((3*eleva m 2 2 i+eleva m 2 2 j)%m=eleva m 5 2 a)

theorem vale (t : llave (3^(k+2)) a i j=true) : 3*2^i+2^j ≡ 2^a [MOD 3^(k+2)] := by
  simp only [llave,correcto,decide_eq_true_eq] at t
  have f (x : ℕ) : x ≡ x%3^(k+2) [MOD 3^(k+2)] := (Nat.mod_mod _ _).symm
  exact Eq.trans (((f (2^i)).mul_left 3).add (f (2^j))) t

def prueba (m d b : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | a,[] => decide (b≤a)
  | a,(i,j)::r => decide (i<j) && decide (j<d) && llave m a i j &&
     prueba m d b (a+(d-j)) r

def CubreEntre (k d a b : ℕ) := ∀ u, a≤u → u<b → Acierta k d (2^u)

theorem tramo (h : prueba (3^(k+2)) d b a s=true) : CubreEntre k d a b := by
  induction s generalizing a with
  | nil =>
    simp only [prueba,decide_eq_true_eq] at h
    intro u v t
    omega
  | cons p s ih =>
    obtain ⟨i,j⟩ := p
    simp only [prueba,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨p,q⟩,e⟩,t⟩ := h
    intro u l r
    by_cases f : a+(d-j)≤u
    · exact ih t u f r
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    exact arco p (by omega : j+n<d) (vale e)

theorem une (h : CubreEntre k d a b) (t : CubreEntre k d b c) : CubreEntre k d a c :=
  fun u l r=>if f : u<b then h u l f else t u (le_of_not_gt f) r

theorem todo (h : CubreEntre k d 0 (largo (k+1))) : Cubre k d 2 :=
  (exacta k d).mpr (fun u=>h u (Nat.zero_le _))

end CodexBArco

#print axioms CodexBArco.correcto
#print axioms CodexBArco.vale
#print axioms CodexBArco.tramo
#print axioms CodexBArco.todo

