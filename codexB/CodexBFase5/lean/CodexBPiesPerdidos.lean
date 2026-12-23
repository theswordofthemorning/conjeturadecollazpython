import CodexBPerdidasV

/- Codex B · La pérdida se transmite desde cada cima par a toda
   rama anterior. En particular falta también su pie admisible. -/
namespace CodexBPiesPerdidos
open Salidas Reinicios CodexBCima CodexBPoda CodexBArbolCima CodexBFila
open CodexBPerdidasV CodexBPrimerExceso CodexBPesoArbol Finset
variable {x y z b h i j t d K W : ℕ}

def Falta (b x : ℕ) := ∃ i, Llega b i x ∧ ¬Ligera i x

theorem hereda (u : Sube y z) (h : Falta b z) : Falta b y := by
  induction u with
  | aqui => exact h
  | mas l r ih =>
    obtain ⟨i,h,t⟩ := ih h
    have a := orden r
    have e := (crece l).1
    have q := tope (fin h)
    exact ⟨i+1,(CodexBProyectaArbol.parte _ _ _).mpr ⟨by omega,h⟩,fun v=>t v.2⟩

theorem pie_falta (u : z%6=2) (p : Falta b z) :
    ∃ y, Admite y ∧ cima y=z ∧ Falta b y := by
  obtain ⟨y,g,e⟩ := pie (by omega : z%3=2)
  exact ⟨y,g,fin_unico (correcta y).1 e (correcta y).2 (by omega),hereda e p⟩

theorem finita (a : Acota b W) (l : W≤K) (m : b<3^(K-W)*t) (u : Falta b y)
    (g : Llega b i y) :
    ¬Llega (b+3^K*t) i (y+CodexBTraslado.paso K i y*t) := by
  obtain ⟨j,e,f⟩ := u
  obtain rfl := una e g
  exact fun v=>f ((exacta e (a e) l m).mp v)

theorem dos (g : Grupo b x h) :
    ∃ S U : Finset ℕ, 4^h≤S.card ∧ U.card=S.card ∧ Disjoint S U ∧
      (∀ z∈S, z%6=2 ∧ Falta b z) ∧
      (∀ y∈U, Admite y ∧ cima y∈S ∧ Falta b y) := by
  classical
  obtain ⟨d,j,k,S,u,_,q⟩ := g
  have w (z : ℕ) (t : z∈S) : z%6=2 ∧ Falta b z :=
    ⟨(q z t).1.1,d+j,(q z t).2.1,fuera (q z t).2⟩
  have l (z : ℕ) (t : z∈S) := pie_falta (w _ t).1 (w _ t).2
  choose! f e using l
  have v (y : ℕ) (h : y∈S.image f) : Admite y ∧ cima y∈S ∧ Falta b y := by
    obtain ⟨z,r,rfl⟩ := mem_image.mp h
    exact ⟨(e z r).1,by rwa [(e z r).2.1],(e z r).2.2⟩
  refine ⟨S,S.image f,u,card_image_of_injOn ?_,?_,w,v⟩
  · intro a p b q h
    exact (e _ p).2.1.symm.trans ((congrArg cima h).trans (e _ q).2.1)
  exact disjoint_left.mpr (fun z g v' => by have := (v z v').1.1;have := (w z g).1;omega)

theorem cuenta (g : Grupo b x h) :
    ∃ S : Finset ℕ, 2*4^h≤S.card ∧ ∀ y∈S, Falta b y := by
  obtain ⟨S,U,p,q,d,f,r⟩ := dos g
  refine ⟨S∪U,by rw [card_union_of_disjoint d];omega,?_⟩
  exact fun y t=>(mem_union.mp t).elim (fun h=>(f y h).2) (fun h=>(r y h).2.2)

end CodexBPiesPerdidos

#print axioms CodexBPiesPerdidos.hereda
#print axioms CodexBPiesPerdidos.finita
#print axioms CodexBPiesPerdidos.dos
#print axioms CodexBPiesPerdidos.cuenta
