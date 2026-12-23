import CodexBAjustaRamas

/- Codex B · Un entero fijo que sigue dando récords arrastra
   muchas entradas que no se conservarían al copiar la cima.
   Toda la construcción hasta la cota es finita. -/
namespace CodexBPerdidasV
open Salidas Reinicios CodexBArbolCima CodexBPesoArbol CodexBPrimerExceso
open CodexBAjustaRamas CodexBTroncoPar CodexBRamasPares CodexBOrdenV
open CodexBCima CodexBFila CodexBPoda CodexBPocasV Finset
variable {x y z j d k b h i w K W t : ℕ}

def PesoBajo (b i z : ℕ) := Llega b i z ∧ 3^peso i z<2^i

def Grupo (b x h : ℕ) := ∃ d j k, ∃ S : Finset ℕ, 4^h≤S.card ∧
  Llega b j x ∧ ∀ z∈S, Entra x k d z ∧ PesoBajo b (d+j) z

theorem junta (a : Ajuste x b j k d) (e : Llega b j x) (v : Entra x k d z) :
    PesoBajo b (d+j) z := by
  obtain ⟨_,f,u,g,_⟩ := v
  refine ⟨⟨by rw [sumar,f,e.1],?_⟩,?_⟩
  · intro i l
    rcases le_or_gt i d with h|h
    · exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ((g _ h).trans_lt a.2))
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [sumar,f]
    exact e.2 _ (by omega)
  rw [Cota.sumaPeso,f,u,add_comm k,add_comm d]
  exact a.1

theorem muchas (q : x%3≠0) :
    ∃ A, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 → Grupo b x h := by
  obtain ⟨A,p,g⟩ := ajusta (by omega : 0<x)
  refine ⟨A+x,by omega,?_⟩
  intro b h r l
  have a := (Nat.le_mul_of_pos_right (A+x) (by positivity : 0<128^h)).trans l
  obtain ⟨j,e⟩ := hasta r
  obtain ⟨t,d,u,w⟩ := g b j h e (by omega) ((Nat.mul_le_mul_right _ (by omega : A≤A+x)).trans l)
  obtain ⟨S,v,f⟩ := CodexBRamasPares.muchas q u
  exact ⟨d,j,_,S,v,e,fun z m=>⟨f z m,junta w e (f z m)⟩⟩

theorem primer (p : 0<x) : ∃ a, iterar a x%3=2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases u : x%2=1
    · exact ⟨1,(crece u).2⟩
    have g : T x=x/2 := by unfold T;split <;> omega
    obtain ⟨a,h⟩ := ih (T x) (by omega) (by omega)
    exact ⟨a+1,h⟩

theorem fijo (p : 0<x) :
    ∃ A a, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 → Grupo b (iterar a x) h := by
  obtain ⟨a,t⟩ := primer p
  obtain ⟨A,q,g⟩ := muchas (show iterar a x%3≠0 by omega)
  refine ⟨A+2^a*x,a,by positivity,?_⟩
  intro b h r l
  have u := (Nat.le_mul_of_pos_right _ (by positivity : 0<128^h)).trans l
  have f : ∀ i<a, iterar i x≤b := fun i v=>
    (CodexBReservaCaja.cota x i).trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) v.le)).trans (by omega))
  exact g b h (CodexBPermanencia.tras f r)
    ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans l)

theorem fuera (u : PesoBajo b i z) : ¬Ligera i z := by
  have a := u.2
  cases i with
  | zero => simp [peso] at a
  | succ i => exact fun h=>a.not_ge h.1

theorem desaparece (u : PesoBajo b i z) (a : Acota b W)
    (l : W≤K) (m : b<3^(K-W)*t) :
    ¬Llega (b+3^K*t) i (z+CodexBTraslado.paso K i z*t) :=
  fun g=>fuera u ((exacta u.1 (a u.1) l m).mp g)

theorem aislado (g : Grupo b x h) : Aislado (b+1) := by
  obtain ⟨_,_,_,S,a,_,v⟩ := g
  obtain ⟨z,m⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) a)
  have u := (v z m).2
  exact ⟨by omega,fun f=>u.2.not_ge (pendiente f u.1)⟩

end CodexBPerdidasV

#print axioms CodexBPerdidasV.muchas
#print axioms CodexBPerdidasV.fijo
#print axioms CodexBPerdidasV.desaparece
#print axioms CodexBPerdidasV.aislado
