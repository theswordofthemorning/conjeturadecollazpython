import CodexBCuarentaYUnoDeCuarentaYCinco

/- Codex B · R301. Dividir una tabla en trozos que el núcleo
   puede comprobar por reducción de enteros. -/
namespace CodexBFilasPorBloques
open IndiceOnce.Conos (valor minimo Hija Activa Factor Finita)
variable {t D A B E K L i j n m : ℕ} {v : ℕ → ℕ} {f : ℕ → Bool}
set_option maxHeartbeats 1700000

def tramo (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => tramo f i k && f (i+k)

theorem contiene (h : tramo f i n=true) (a : i≤j) (b : j < i+n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tramo,Bool.and_eq_true] at h
    by_cases p : j = i+n
    · rw [p];exact h.2
    exact ih h.1 (by omega)

def Hecho (f : ℕ → Bool) (i n : ℕ) := ∀ j, i≤j → j<n → f j=true

theorem parte (f : ℕ → Bool) (i n : ℕ) (h : tramo f i n=true) :
    Hecho f i (i+n) := fun _ a b=>contiene h a b

theorem junta (a : Hecho f i m) (b : Hecho f m n) : Hecho f i n := by
  intro j u v
  by_cases p : j<m
  · exact a j u p
  exact b j (by omega) v

def fila (t D A B E K L : ℕ) (v : ℕ → ℕ) (j : ℕ) : Bool :=
  let m := 3*j+2
  decide (L ≤ v j) && decide (v j ≤ K) &&
    decide (D * valor t v m ≤ A * valor t v (4*m) +
      Activa m * (Factor B E m * minimo t v (Hija m)))

theorem comprueba (a : 0<t) (l : 0<L)
    (h : ∀ j, j<3*t → fila t D A B E K L v j=true) :
    Finita t D A B E K v ∧ ∀ j, j<3*t → L≤v j := by
  simp only [fila,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨⟨a,fun j b=>⟨l.trans_le (h j b).1.1,(h j b).1.2⟩,?_⟩,fun j b=>(h j b).1.1⟩
  intro m b c
  have p := (h (m/3) (by omega)).2
  rwa [show 3*(m/3)+2=m by omega] at p

end CodexBFilasPorBloques
#print axioms CodexBFilasPorBloques.contiene
#print axioms CodexBFilasPorBloques.parte
#print axioms CodexBFilasPorBloques.junta
#print axioms CodexBFilasPorBloques.comprueba
