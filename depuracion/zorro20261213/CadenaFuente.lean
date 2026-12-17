/- Todo terminal de una componente finita pertenece a un circuito
   o se alcanza desde el mínimo por el emparejamiento global. -/
import EmparejarFuente
namespace CadenaFuente
open TechoTerminal MinimosTecho EmparejarFuente
variable {x y z w M m i j k : Nat}

def Pasos : Nat → Nat → Nat → Prop
  | 0,x,y => x=y
  | j+1,x,y => ∃ z, Par x z ∧ Pasos j z y

def Alcanza (x y : Nat) := ∃ k, Pasos k x y
def Circular (x : Nat) := ∃ k, Pasos (k+1) x x

theorem uno (p : Par x y) : Pasos 1 x y := ⟨y,p,rfl⟩

theorem unir (p : Pasos i x y) (q : Pasos j y z) : Pasos (i+j) x z := by
  induction i generalizing x with
  | zero =>
    change x=y at p
    rwa [Nat.zero_add,p]
  | succ i ih =>
    obtain ⟨a,b,c⟩ := p
    rw [Nat.succ_add]
    exact ⟨a,b,ih c⟩

theorem quitar (p : Pasos i x y) (q : Pasos j x z) (u : i≤j) :
    Pasos (j-i) y z := by
  induction i generalizing x j with
  | zero =>
    change x=y at p
    rwa [Nat.sub_zero,← p]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨a,b,c⟩ := p
      obtain ⟨d,e,f⟩ := q
      rw [← destino b e] at f
      rw [Nat.add_sub_add_right]
      exact ih c f (by omega)

theorem repetir (p : Pasos i x y) (q : Pasos j x y) (u : i<j) : Circular y := by
  have a := quitar p q (by omega)
  exact ⟨j-i-1,by rwa [show j-i-1+1=j-i by omega]⟩

theorem ultimo (p : Pasos (i+1) x y) : ∃ z, Pasos i x z ∧ Par z y := by
  induction i generalizing x with
  | zero =>
    obtain ⟨a,t,h⟩ := p
    change a=y at h
    exact ⟨x,rfl,h ▸ t⟩
  | succ i ih =>
    obtain ⟨a,t,h⟩ := p
    obtain ⟨z,u,v⟩ := ih h
    exact ⟨z,⟨a,t,u⟩,v⟩

theorem circular (p : Par x y) : Circular x ↔ Circular y := by
  constructor
  · rintro ⟨k,z,t,a⟩
    rw [← destino p t] at a
    exact ⟨k,unir a (uno p)⟩
  rintro ⟨k,q⟩
  obtain ⟨z,t,a⟩ := ultimo q
  rw [← origen p a] at t
  exact ⟨k,y,p,t⟩

theorem antecesores (p : Nodo x) (r : Red M x m) (g : ∀ a, Red M m a → m≤a)
    (q : ¬Alcanza m x) (i : Nat) : ∃ z, z≤M ∧ Nodo z ∧ Red M z m ∧ Pasos i z x := by
  induction i with
  | zero => exact ⟨x,(limites r).2.1,p,r,rfl⟩
  | succ i ih =>
    obtain ⟨z,_,a,b,c⟩ := ih
    have u := g z (.vuelta b)
    have v : z≠m := by rintro rfl; exact q ⟨i,c⟩
    obtain ⟨w,t,d⟩ := previa a b (by omega)
    exact ⟨w,(limites d).2.1,(extremos t).1,.unir d b,z,t,c⟩

theorem clasificar (p : Nodo x) (r : Red M x m) (g : ∀ a, Red M m a → m≤a) :
    Alcanza m x ∨ Circular x := by
  by_cases u : Alcanza m x
  · exact Or.inl u
  right
  have b := antecesores p r g u
  let f (i : Nat) := Classical.choose (b i)
  have a (i : Nat) : f i≤M ∧ Nodo (f i) ∧ Red M (f i) m ∧ Pasos i (f i) x :=
    Classical.choose_spec (b i)
  apply Classical.byContradiction
  intro d
  have := Franjas.palomar (m:=M+2) (n:=M+1) f
    (fun i _ => Nat.lt_succ_of_le (a i).1) (by
      intro i j e _ t
      have w := (a i).2.2.2
      rw [t] at w
      exact d (repetir w (a j).2.2.2 e))
  omega

end CadenaFuente
#print axioms CadenaFuente.quitar
#print axioms CadenaFuente.circular
#print axioms CadenaFuente.antecesores
#print axioms CadenaFuente.clasificar
