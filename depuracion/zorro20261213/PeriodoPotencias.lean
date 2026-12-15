/- Tritonas. Periodicidad final de las mejoras proporcionales
   con un límite cualquiera sobre d. -/
import Progresion
namespace TresMarcas.Ultimo.Potencias

open Salidas Reinicios

def UltimoImpar (k j v f g d : Nat) :=
  ∃ i, i<j ∧ 2*k+(i+1)=j+d ∧ iterar i v%2=1 ∧ Reinicios.peso (i+1) v+f=g

def Patron (k z j g d : Nat) :=
  Proporcional k z j g ∧
    ((iterar j z=1 ∧ UltimoImpar k j (3*z+2) 1 g d) ∨
     (iterar j (3*z+2)=1 ∧ UltimoImpar k j z 0 g d))

def Acotada (B k : Nat) := ∃ z j g d, d≤B ∧ Patron k z j g d

theorem conservaCorte {k j v f g d : Nat} (h : UltimoImpar k j v f g d) (s b : Nat) :
    UltimoImpar (k+s) (j+2*s) (v+2^j*b) f g d := by
  obtain ⟨i,l,a,p,r⟩ := h
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  have t : 2^j*b=2^(i+1)*(2^n*b) := by rw [e,Nat.pow_add,Nat.mul_assoc]
  refine ⟨i,by omega,by omega,?_,?_⟩
  · rw [t,Nat.pow_succ 2 i,Nat.mul_assoc,(alzar i v _).1]
    rw [←Nat.mul_assoc (3^_),Nat.mul_comm (3^_) 2,Nat.mul_assoc]
    omega
  rw [t,(alzar (i+1) v _).2,r]

theorem propaga {k z j g d : Nat} (p : Patron k z j g d)
    {s b : Nat} (e : 4^s=1+3^g*(3*b)) :
    Patron (k+s) (z+2^j*(3*b)) (j+2*s) g d := by
  refine ⟨serie p.1 e,?_⟩
  have w : 3*(z+2^j*(3*b))+2=3*z+2+2^j*(3^1*(3*b)) := by grind
  rw [w]
  have pos := Nat.pow_pos (by decide : 0<3) (n:=k+1)
  rcases p.2 with ⟨a,c⟩|⟨a,c⟩
  · have f : Reinicios.peso j z=g := by
      rcases p.1.2.2.2 with h|h
      · exact h.2.2.1
      omega
    have u := alza (a:=0) e a (by simpa using f)
    simp only [Nat.pow_zero,Nat.one_mul] at u
    exact Or.inl ⟨u.1,conservaCorte c s _⟩
  have f : Reinicios.peso j (3*z+2)+1=g := by
    rcases p.1.2.2.2 with h|h
    · omega
    exact h.2.2.1
  exact Or.inr ⟨(alza (a:=1) e a f).1,conservaCorte c s _⟩

theorem pasoComun {k B : Nat} (h : Acotada B k) (n : Nat) :
    Acotada B (k+3^(B+2)*n) := by
  obtain ⟨z,j,g,d,l,p⟩ := h
  have aux : ∀ i v, Reinicios.peso i v≤i := by
    intro i
    induction i with
    | zero => intro v; exact Nat.le_refl _
    | succ i ih =>
      intro v
      rw [Reinicios.peso]
      have := ih (T v)
      omega
  have h1 := p.1.2.2.1
  have a : g≤B+2 := by
    rcases p.2 with ⟨_,i,_,u,_,t⟩|⟨_,i,_,u,_,t⟩
    · have := aux (i+1) (3*z+2)
      omega
    have := aux (i+1) z
    omega
  obtain ⟨q,r⟩ := Nat.pow_dvd_pow 3 a
  obtain ⟨b,e⟩ := periodo g (q*n)
  rw [←Nat.mul_assoc,←r] at e
  exact ⟨_,_,g,d,l,propaga p e⟩

theorem estabiliza {P : Nat → Prop} {q : Nat} (l : 0<q)
    (h : ∀ k, P k → ∀ n, P (k+q*n)) :
    ∃ N, ∀ k≥N, P k ↔ P (k+q) := by
  have aux : ∀ m, ∃ N, ∀ k≥N, k%q<m → P (k+q) → P k := by
    intro m
    induction m with
    | zero => exact ⟨0,by intros; omega⟩
    | succ m ih =>
      obtain ⟨N,e⟩ := ih
      by_cases a : ∃ u, u%q=m ∧ P u
      · obtain ⟨u,r,p⟩ := a
        refine ⟨max N u,?_⟩
        intro k hk t v
        by_cases s : k%q<m
        · exact e k (by omega) s v
        have c := Nat.div_le_div_right (c:=q) (show u≤k by omega)
        have g := Nat.div_add_mod k q
        have b := Nat.div_add_mod u q
        have eq : k=u+q*(k/q-u/q) := by
          rw [Nat.mul_sub]
          have := Nat.mul_le_mul_left q c
          omega
        rw [eq]
        exact h _ p _
      refine ⟨N,?_⟩
      intro k hk t v
      by_cases s : k%q<m
      · exact e k hk s v
      have r : (k+q)%q=m := by
        have := Nat.add_mul_mod_self_left k q 1
        rw [Nat.mul_one] at this
        omega
      exact (a ⟨_,r,v⟩).elim
  obtain ⟨N,e⟩ := aux q
  exact ⟨N, fun k hk => ⟨fun u => by simpa using h k u 1, e k hk (Nat.mod_lt _ l)⟩⟩

theorem periodica (B : Nat) :
    ∃ N, ∀ k≥N, Acotada B k ↔ Acotada B (k+3^(B+2)) :=
  estabiliza (Nat.pow_pos (by decide)) (fun _ h n => pasoComun h n)

#print axioms conservaCorte
#print axioms propaga
#print axioms pasoComun
#print axioms periodica
end TresMarcas.Ultimo.Potencias
