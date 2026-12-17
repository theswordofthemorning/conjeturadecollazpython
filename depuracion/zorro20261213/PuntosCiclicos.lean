/- Todos los puntos de ciclos que caben por debajo de N, sin
   multiplicidad de períodos ni elección de un representante. -/
import PeriodoAltura
namespace PuntosCiclicos
open Salidas PalabrasExcursion UnionCiclos CicloTecho
variable {k N n h q x y : Nat} {P : Nat → Prop}

def Acotado (N x : Nat) :=
  (∃ d, Ciclo x d) ∧ ∀ i, iterar i x<N

def cota (h q : Nat) :=
  h*h+min (SumaBinomial.total h (LongitudBinomial.cargo q)) (CapasPrefijos.bosque q h 0)

theorem trasladar (a : Acotado N x) (j : Nat) : Acotado N (iterar j x) := by
  obtain ⟨⟨d,p⟩,g⟩ := a
  refine ⟨⟨d,p.1,?_,?_⟩,?_⟩
  · rw [← sumar j d,Nat.add_comm j,sumar,p.2.1]
  · intro i
    rw [← sumar]; exact p.2.2 _
  intro i
  rw [← sumar]; exact g _

theorem anterior (a : Acotado N x) : ∃ z, Acotado N z ∧ T z=x := by
  obtain ⟨d,p⟩ := a.1
  have b := p.1
  refine ⟨_,trasladar a (d-1),?_⟩
  change iterar 1 (iterar (d-1) x)=x
  rw [← sumar,show d-1+1=d by omega,p.2.1]

theorem lista (P : Nat → Prop) (n : Nat) : ∃ (k : Nat) (f : Nat → Nat),
    (∀ i, i<k → P (f i) ∧ f i<n) ∧
    (∀ i j, i<j → j<k → f i≠f j) ∧
    ∀ x, P x → x<n → ∃ i, i<k ∧ f i=x := by
  induction n with
  | zero => exact ⟨0,id,fun _ t => by omega,fun _ _ _ t => by omega,fun _ _ t => by omega⟩
  | succ n ih =>
    obtain ⟨k,f,a,b,c⟩ := ih
    by_cases p : P n
    · let u (i : Nat) := if i=k then n else f i
      refine ⟨k+1,u,?_,?_,?_⟩
      · intro i t
        unfold u
        split
        · exact ⟨p,by omega⟩
        obtain ⟨v,w⟩ := a i (by omega)
        exact ⟨v,by omega⟩
      · intro i j t r
        unfold u
        rw [if_neg (by omega : i≠k)]
        split
        · have := (a i (by omega)).2
          omega
        exact b i j t (by omega)
      intro x v w
      by_cases d : x=n
      · exact ⟨k,by omega,by simp [u,d]⟩
      obtain ⟨i,g,e⟩ := c x v (by omega)
      exact ⟨i,by omega,by unfold u; rw [if_neg (by omega : i≠k),e]⟩
    refine ⟨k,f,fun i t => ⟨(a i t).1,Nat.lt_succ_of_lt (a i t).2⟩,b,?_⟩
    intro x v w
    have : x≠n := fun e => p (by rwa [← e])
    exact c x v (by omega)

theorem finitos (N : Nat) :
    ∃ n f v, Ciclos f v n N ∧ ∀ x, Acotado N x → ∃ i, i<n ∧ f i=x := by
  obtain ⟨n,f,a,b,c⟩ := lista (Acotado N) N
  have y (x : Nat) (u : Acotado N x) := c x u (u.2 0)
  have e (i : Nat) : ∃ j, i<n → j<n ∧ T (f j)=f i := by
    by_cases h : i<n
    · obtain ⟨z,p,t⟩ := anterior (a i h).1
      obtain ⟨j,g,r⟩ := y _ p
      exact ⟨j,fun _ => ⟨g,by rwa [r]⟩⟩
    exact ⟨0,fun v => False.elim (h v)⟩
  have u (i : Nat) := Classical.choose_spec (e i)
  refine ⟨n,f,fun i => Classical.choose (e i),⟨?_,fun i t => (a i t).2,b,?_,
    fun i t => (u i t).1,fun i t => (u i t).2⟩,y⟩
  · intro i t
    obtain ⟨d,p⟩ := (a i t).1.1
    exact Nat.lt_trans (by decide) (p.2.2 0)
  intro i t
  obtain ⟨j,h,r⟩ := y _ (trasladar (a i t).1 1)
  exact ⟨j,h,r.symm⟩

theorem contar (p : Muchos k P) (b : ∀ x, P x → x<N) : k≤N := by
  obtain ⟨f,u,d⟩ := p
  exact Franjas.palomar f (fun i t => b _ (u i t))
    (fun i j v w e => by have := d i j (by omega) w e; omega)

theorem puntos (s : 3^q≤2^h) (p : Muchos k (Acotado (2^h))) : k≤cota h q := by
  obtain ⟨n,f,v,u,w⟩ := finitos (2^h)
  classical
  have t : Muchos k (fun i => i<n) :=
    imagen (f:=fun x => if a : Acotado (2^h) x then Classical.choose (w x a) else 0)
      p (fun x a => by rw [dif_pos a]; exact (Classical.choose_spec (w x a)).1)
      (fun x y a b e => by
        rw [dif_pos a,dif_pos b] at e
        have g := (Classical.choose_spec (w x a)).2
        rw [e,(Classical.choose_spec (w y b)).2] at g
        exact g.symm)
  exact Nat.le_trans (contar t (fun _ b => b)) (SumaPeriodos.sumaPeriodos u s)

end PuntosCiclicos
#print axioms PuntosCiclicos.finitos
#print axioms PuntosCiclicos.puntos
