/- Emparejar palabras complementarias para controlar el tamaño de las ramas. -/
import SemillasBanda
namespace IndiceOnce.Semillas
open Copa Salidas
set_option maxHeartbeats 1300000

def Distintas (N : Nat) (f : Nat → Nat) :=
  ∀ i j, i<N → j<N → f i=f j → i=j

theorem arbol {y : Nat} (p : Apta y) (d : Nat) :
    ∃ f, Distintas (2^d) f ∧ (∀ i, i<2^d →
      Apta (f i) ∧ (Llega (f i) ↔ Llega y)) ∧
      ∀ i j, i+j+1=2^d → f i*f j≤128^d*(y*y) := by
  classical
  induction d with
  | zero =>
    exact ⟨fun _ => y,fun i j hi hj _ => by omega,fun i _ => ⟨p,Iff.rfl⟩,fun _ _ _ => by simp⟩
  | succ d ih =>
    obtain ⟨f,hf,r,t⟩ := ih
    have z (a : Nat) : ∃ u v, Apta a → Hija a u ∧ Hija a v ∧ u≠v ∧ 3*u≤16*a := by
      by_cases e : Apta a
      · obtain ⟨u,v,h⟩ := dos e
        exact ⟨u,v,fun _ => h⟩
      exact ⟨0,0,fun b => (e b).elim⟩
    let l := fun a => Classical.choose (z a)
    let g := fun a => Classical.choose (Classical.choose_spec (z a))
    have par (a : Nat) (e : Apta a) : Hija a (l a) ∧ Hija a (g a) ∧ l a≠g a ∧ 3*l a≤16*a :=
      Classical.choose_spec (Classical.choose_spec (z a)) e
    let h := fun i : Nat => if i%2=0 then l (f (i/2)) else g (f (i/2))
    have mitad {i : Nat} (b : i<2^(d+1)) : i/2<2^d := by rw [Nat.pow_succ] at b; omega
    have hh (i : Nat) (b : i<2^(d+1)) : Hija (f (i/2)) (h i) := by
      have e := par _ (r _ (mitad b)).1
      unfold h
      split
      · exact e.1
      · exact e.2.1
    refine ⟨h,?_,?_,?_⟩
    · intro i j hi hj e
      have a := (hh i hi).1
      rw [e] at a
      have s := unico (r _ (mitad hi)).1 (r _ (mitad hj)).1 a (hh j hj).1
      have u := hf _ _ (mitad hi) (mitad hj) s
      have v := (par _ (r _ (mitad hj)).1).2.2.1
      unfold h at e
      rw [u] at e
      split at e <;> split at e <;> omega
    · intro i hi
      obtain ⟨a,b,c⟩ := hh i hi
      have z := r _ (mitad hi)
      exact ⟨b,(igual a).trans z.2⟩
    · intro i j e
      rw [Nat.pow_succ] at e
      have hi := par _ (r (i/2) (by omega)).1
      have hj := par _ (r (j/2) (by omega)).1
      have c := Nat.mul_le_mul_left 128 (t (i/2) (j/2) (by omega))
      rw [Nat.pow_succ',Nat.mul_assoc]
      apply Nat.le_trans _ c
      have prod {m n p q : Nat} (u : 3*m≤16*p) (v : 3*n≤64*q) :
          m*n≤128*(p*q) := by
        have z := Nat.mul_le_mul u v
        rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 16] at z
        omega
      unfold h
      by_cases k : i%2=0
      · rw [if_pos k,if_neg (show ¬j%2=0 by omega)]
        exact prod hi.2.2.2 hj.2.1.2.2
      · rw [if_neg k,if_pos (show j%2=0 by omega),Nat.mul_comm,Nat.mul_comm (f (i/2))]
        exact prod hj.2.2.2 hi.2.1.2.2

theorem mitad {y d X : Nat} (p : Apta y) (h : 128^(d+1)*(y*y)≤X*X) :
    ∃ g, Distintas (2^d) g ∧ ∀ i, i<2^d →
      Apta (g i) ∧ g i≤X ∧ (Llega (g i) ↔ Llega y) := by
  obtain ⟨f,hf,r,t⟩ := arbol p (d+1)
  rw [Nat.pow_succ] at hf r t
  let k := fun i => if f i≤X then i else 2^d*2-1-i
  have a (i : Nat) (b : i<2^d) : k i<2^d*2 := by unfold k; split <;> omega
  refine ⟨fun i => f (k i),?_,?_⟩
  · intro i j bi bj e
    have u := hf _ _ (a i bi) (a j bj) e
    unfold k at u
    split at u <;> split at u <;> omega
  · intro i bi
    obtain ⟨u,v⟩ := r _ (a i bi)
    refine ⟨u,?_,v⟩
    change f (k i)≤X
    unfold k
    split
    · assumption
    · rename_i e
      apply Nat.le_of_not_gt
      intro q
      have l := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge e) q
      exact Nat.not_lt_of_ge (Nat.le_trans (t i _ (by omega)) h) l

theorem muchas {y d X : Nat} (p : Apta y) (h : 128^(d+1)*(y*y)≤X*X) :
    ∃ f, Distintas (2^d) f ∧ ∀ i, i<2^d →
      X≤f i ∧ f i<4*X ∧ (Llega (2*f i-1) ↔ Llega y) := by
  classical
  obtain ⟨g,hg,r⟩ := mitad p h
  have z (i : Nat) : ∃ n, i<2^d → X≤n ∧ n<4*X ∧ Previa (g i) (2*n-1) := by
    by_cases b : i<2^d
    · obtain ⟨q,eq⟩ := situar (r i b).1 (r i b).2.1
      exact ⟨q,fun _ => eq⟩
    exact ⟨0,fun e => (b e).elim⟩
  let f := fun i => Classical.choose (z i)
  have val (i : Nat) (b : i<2^d) : X≤f i ∧ f i<4*X ∧ Previa (g i) (2*f i-1) :=
    Classical.choose_spec (z i) b
  refine ⟨f,?_,?_⟩
  · intro i j a b e
    have v := (val i a).2.2
    rw [e] at v
    exact hg i j a b (unico (r i a).1 (r j b).1 v (val j b).2.2)
  · intro i b
    obtain ⟨a,c,v⟩ := val i b
    exact ⟨a,c,(igual v).trans (r i b).2.2⟩

theorem inicio (f : ¬UnaClase.Todas) : ∃ y, Apta y ∧ ¬Llega y := by
  apply Classical.byContradiction
  intro h
  apply f
  intro n hn
  obtain ⟨i,x,rfl,o⟩ := SaltoTrece.descomponer n hn
  have b : 0<x := by
    apply Nat.pos_of_ne_zero
    intro j
    rw [j,Nat.mul_zero] at hn
    omega
  have e : T x=(3*x+1)/2 := paso _ (by omega)
  obtain ⟨j,y,a,g⟩ := SaltoTrece.descomponer (T x) (by omega)
  have d : y%3≠0 := by
    intro l
    have k : T x%3=0 := by rw [a,Nat.mul_mod,l]; simp
    omega
  have p : Apta y := ⟨by omega,g,d⟩
  have u := avanza (T x) j
  rw [a,dobles,←a,un_paso] at u
  have v := avanza (2^i*x) i
  rw [dobles] at v
  exact v.mp (u.mp (Classical.byContradiction (fun m => h ⟨y,p,m⟩)))

#print axioms arbol
#print axioms mitad
#print axioms muchas
#print axioms inicio
end IndiceOnce.Semillas
