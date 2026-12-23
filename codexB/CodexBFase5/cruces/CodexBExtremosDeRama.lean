import CodexBNoventaYOcho

/- Codex B · Certificar sin una exploración externa que en una
   bifurcación no queda otro candidato menor. Se usan condiciones
   suficientes para ausencia de entrada o de salida. -/
namespace CodexBExtremosDeRama
open CodexBTextoDeUves CodexBRutaAbierta CodexBRestosDeEntrada CodexBUltimoBrazo
open CodexBDosExcepciones CodexBNudoCorto CodexBPrevioDeV CodexBCincoPuertas
open CodexBSufijoDeCinco CodexBRegresaPorUves
open Salidas (T iterar)
attribute [local irreducible] T iterar QuinceMenos.pendientes catorce veintiocho
variable {x y z w a b q n m i : ℕ}

def C14 (x y : ℕ) := Cita (x%589824) (y%589824) 14 x y
def C28 (x y : ℕ) := Nudo (x%589824) (y%589824) x y
def Inicio (x : ℕ) := V x%19683∉catorce ∧ V x%6561∉veintiocho
def Final (x : ℕ) := iterar 14 x%4≠2 ∧ iterar 16 x%4096∉[3455,1215,2719,1983,1951]

theorem ruta14 (e : C14 x y) : Ruta x y 1 := una (d:=Pieza.una _ _) e
theorem ruta28 (e : C28 x y) : Ruta x y 2 := una (d:=Pieza.dos _ _) e
theorem inicial (p : Inicio x) : ¬previo x := fun h=>(resto h).elim p.1 p.2

theorem falta14 (p : iterar 14 x%4≠2) (h : Cita a b 14 x y) : False := by
  have e := CodexBNudoDeV.cuatro h.2.1
  apply p
  rw [h.2.2,V];omega

theorem una_imposible (p : iterar 14 x%4≠2) (h : Ruta x y 1) : False := by
  rcases primera h with u|⟨d,z,k,_,e,_,w⟩
  · omega
  cases d with
  | una _ _ => exact falta14 p e
  | dos _ _ => rw [paso] at w;omega

theorem termina (p : Final x) (h : Ruta x y n) : n=0 := by
  rcases primera h with u|⟨d,z,k,_,e,_,w⟩
  · exact u.2
  cases d with
  | una _ _ => exact (falta14 p.1 e).elim
  | dos r s =>
    rw [enlace] at e
    obtain ⟨j,f⟩ := e.2.2.1
    have a := (cinco e.2.1.1).1
    exfalso
    apply p.2
    rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,puerta]
    split_ifs <;> simp

theorem prolonga (p : Final z) (a : Ruta x z n) (b : Ruta x w m) :
    ∃ i, Ruta w z i ∧ n=m+i := by
  have l : m≤n := by
    by_contra! t
    have := termina p (anterior a b t.le)
    omega
  exact ⟨n-m,anterior b a l,by omega⟩

def Rama (q x b n : ℕ) := Ruta x b n ∧ ∀ y m, Ruta y b m → (y=x ∧ m=n) ∨ q≤y

theorem base (q : ℕ) (h : Inicio x) : Rama q x x 0 :=
  ⟨quieta _,fun _ _ p=>Or.inl (vacia p (inicial h))⟩

theorem amplia (p : Rama q x b n) (h : C28 b z) (f : V z%19683∉catorce) (l : q≤z) :
    Rama q x z (n+2) := by
  refine ⟨une p.1 (ruta28 h),?_⟩
  intro y m g
  rcases CodexBRutaAbierta.ultima g with u|⟨d,w,k,_,e,r,t⟩
  · right;omega
  cases d with
  | una _ _ => exact (f (corto e)).elim
  | dos a c =>
    have eq := (atras e h).2
    subst w
    rcases p.2 _ _ r with u|u
    · rw [paso] at t;left;omega
    exact Or.inr u

end CodexBExtremosDeRama
#print axioms CodexBExtremosDeRama.inicial
#print axioms CodexBExtremosDeRama.termina
#print axioms CodexBExtremosDeRama.prolonga
#print axioms CodexBExtremosDeRama.amplia
