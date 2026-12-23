/- The finite sum used below is included explicitly for a standalone build. -/
namespace TiempoTecho
def suma (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => suma d k+d k
end TiempoTecho
/- Palabras inversas, con el último paso a la cabeza. Los
   numeradores a peso y largo fijos están separados en 2*3^r. -/
namespace SeparacionTernaria
open TiempoTecho
variable {v w : List Bool} {q p r h n : Nat}

def peso : List Bool → Nat
  | [] => 0
  | false :: w => peso w
  | true :: w => peso w+1

def num : List Bool → Nat
  | [] => 0
  | false :: w => 2*num w
  | true :: w => 2*num w+3^peso w

theorem impar (r : Nat) : 3^r%2=1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

theorem inyectiva (l : v.length=w.length) (a : peso v=peso w) (b : num v=num w) :
    v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons e v ih =>
    cases w with
    | nil => simp at l
    | cons d w =>
      have u := impar (peso v)
      have t := impar (peso w)
      have z : v.length=w.length := by simpa using l
      cases e <;> cases d <;> simp only [peso,num] at a b
      · rw [ih z a (by omega)]
      · omega
      · omega
      have h : peso v=peso w := by omega
      rw [h] at b
      rw [ih z h (by omega)]

theorem inferior (v : List Bool) : 3^peso v≤num v+2^v.length := by
  induction v with
  | nil => decide
  | cons e v ih =>
    cases e <;> simp only [peso,num,List.length_cons,Nat.pow_succ] <;> omega

theorem salto (u : q%2=1) (t : p%2=1) (a : q<p) (b : ∃ i, p=q+3^r*i) :
    q+2*3^r≤p := by
  obtain ⟨i,e⟩ := b
  have w : 2≤i := by
    have := impar r
    cases i with
    | zero => simp at e; omega
    | succ i =>
      cases i with
      | zero => simp at e; omega
      | succ i => omega
  have := Nat.mul_le_mul_left (3^r) w
  omega

theorem sumaCapa (f : Nat → Nat)
    (g : ∀ i, i<n → 3^r≤f i+2^h)
    (o : ∀ i, i<n → f i%2=1)
    (d : ∀ i, i+1<n → f i<f (i+1) ∧ ∃ j, f (i+1)=f i+3^r*j) :
    n*n*3^r≤suma (fun i => f i+2^h) n := by
  have u (i : Nat) (a : i<n) : (2*i+1)*3^r≤f i+2^h := by
    induction i with
    | zero => simpa using g 0 a
    | succ i ih =>
      have v := salto (o i (by omega)) (o _ a) (d i a).1 (d i a).2
      have := ih (by omega)
      rw [show 2*(i+1)+1=2*i+1+2 by omega,Nat.add_mul]
      omega
  suffices ∀ j, j≤n → j*j*3^r≤suma (fun i => f i+2^h) j from this n (Nat.le_refl _)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro a
    have v := ih (by omega)
    have w := u j a
    rw [show (j+1)*(j+1)=j*j+(2*j+1) by rw [Nat.mul_succ,Nat.succ_mul]; omega,
        Nat.add_mul,suma]
    exact Nat.add_le_add v w

end SeparacionTernaria
#print axioms SeparacionTernaria.inyectiva
#print axioms SeparacionTernaria.inferior
#print axioms SeparacionTernaria.salto
#print axioms SeparacionTernaria.sumaCapa
