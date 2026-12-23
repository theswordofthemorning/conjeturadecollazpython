import CodexBElRelojDeLasParidades

/- Codex B · R274. Si una pareja de inicio i<j acuerda n
   cifras con j≤n, pero difiere al leer una más, ninguna
   pareja con segundo inicio en j..n+1 acuerda n+1 cifras.
   El último lugar faltante se reconoce por una suma. -/
namespace CodexBDosVentanasQueSeDesplazan
open CodexBPrimerasPosicionesDeUnTexto (Igual)
variable {s : ℕ → ℕ} {i j k n r t m d : ℕ}
set_option maxHeartbeats 1650000

def suma (s : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => suma s i n+s (i+n)

theorem inicia (s : ℕ → ℕ) (i n : ℕ) :
    suma s i (n+1)=s i+suma s (i+1) n := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [suma,ih,suma,add_assoc,show i+1+n = i+(n+1) by omega]

theorem traslada (a : Igual s i (i+d) n) (b : i≤t) (c : t ≤ i+n) :
    suma s t d=suma s i d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le b
  induction u with
  | zero => rfl
  | succ u ih =>
    have e := a u (by omega)
    have v := inicia s (i+u) d
    rw [suma,show i+u+d = i+d+u by omega,←e,ih (by omega) (by omega)] at v
    rw [←add_assoc]
    omega

theorem prohibe (b : i<j) (a : j≤n) (u : Igual s i j n) (e : s (i+n)≠s (j+n))
    (l : r<t) (z0 : j≤t) (m : t≤n+1) : ¬Igual s r t (n+1) := by
  intro g
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  have z : j = i+(d+1) := by omega
  have v : Igual s i (i+(d+1)) n := by rw [←z];exact u
  let y := j+n-t+r
  have A : i≤y-d := by unfold y;omega
  have B : y-d ≤ i+n := by unfold y;omega
  have f : ∀ k≤d, s (y-d+k)=s (i+n+1+k) := by
    intro k w
    let p := i+n+1+k-t
    have c := g p (by unfold p;omega)
    rw [show r+p=y-d+k by unfold p y;omega,show t+p = i+n+1+k by unfold p;omega] at c
    exact c
  have q (k : ℕ) (w : k≤d) : suma s (y-d) k=suma s (i+n+1) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [suma,suma,ih (by omega),f k (by omega)]
  have k := (traslada v A B).trans (traslada v (by omega : i ≤ i+n) le_rfl).symm
  rw [inicia s (i+n) d,suma,q d le_rfl] at k
  apply e
  have t := f d le_rfl
  rw [show i+n+1+d=j+n by omega] at t
  omega

end CodexBDosVentanasQueSeDesplazan
#print axioms CodexBDosVentanasQueSeDesplazan.inicia
#print axioms CodexBDosVentanasQueSeDesplazan.traslada
#print axioms CodexBDosVentanasQueSeDesplazan.prohibe

