/- Clasificación con todas las flechas ya activas y sin usar
   información de la red por encima del techo dado. -/
import EmparejarTecho
namespace CadenaTecho
open TechoTerminal MinimosTecho EmparejarFuente EmparejarTecho FuenteTerminal
variable {M x y z m s n i j : Nat}

theorem anteriores (p : Nodo x) (r : Red M x m) (g : ∀ a, Red M m a → m≤a)
    (q : ¬∃ i, Ruta M i m x) (i : Nat) :
    ∃ z, z≤M ∧ Nodo z ∧ Red M z m ∧ Ruta M i z x := by
  induction i with
  | zero => exact ⟨x,(limites r).2.1,p,r,rfl⟩
  | succ i ih =>
    obtain ⟨z,_,a,b,c⟩ := ih
    have u := g z (.vuelta b)
    have v : z≠m := by rintro rfl; exact q ⟨i,c⟩
    obtain ⟨w,t⟩ := entrada a b (by omega)
    have d := red t
    exact ⟨w,(limites d).2.1,(extremos (par t)).1,.unir d b,z,t,c⟩

theorem clasificar (p : Nodo x) (r : Red M x m) (g : ∀ a, Red M m a → m≤a) :
    (∃ i, Ruta M i m x) ∨ Circuito M x := by
  by_cases u : ∃ i, Ruta M i m x
  · exact Or.inl u
  right
  have b := anteriores p r g u
  let f (i : Nat) := Classical.choose (b i)
  have a (i : Nat) : f i≤M ∧ Nodo (f i) ∧ Red M (f i) m ∧ Ruta M i (f i) x :=
    Classical.choose_spec (b i)
  apply Classical.byContradiction
  intro d
  have := Franjas.palomar (m:=M+2) (n:=M+1) f
    (fun i _ => Nat.lt_succ_of_le (a i).1) (by
      intro i j e _ t
      have w := (a i).2.2.2
      rw [t] at w
      have b := cortar w (a j).2.2.2 (by omega)
      exact d ⟨j-i-1,by rwa [show j-i-1+1=j-i by omega]⟩)
  omega

theorem uno (p : Nodo x) (r : Red M x 1) : Circuito M x := by
  rcases clasificar p r (fun _ t => (limites t).2.2.1) with ⟨i,t⟩|v
  · cases i with
    | zero => change 1=x at t; have := p.1; omega
    | succ i =>
      obtain ⟨z,a,_⟩ := t
      have := (extremos (par a)).1.1
      omega
  exact v

theorem cerrada (f : Fuente n s) (b : M<24*n+17)
    (r : Red M s m) (g : ∀ a, Red M m a → m≤a) : ∃ i, Ruta M i m s := by
  rcases clasificar (nodo f) r g with v|⟨i,y,t,_⟩
  · exact v
  exact False.elim (sinSalida ⟨n,f,b⟩ t)

theorem sinEntrada (g : ∀ a, Red M m a → m≤a) (p : Ruta M (i+1) x m) : False := by
  obtain ⟨_,_,t⟩ := ultima p
  obtain ⟨a,r,h⟩ := sale t
  exact Nat.not_le.mpr h (g a r)

theorem separados (g : ∀ a, Red M m a → m≤a) (t : Ruta M i m x) :
    ¬Circuito M x := by
  induction i generalizing x with
  | zero =>
    change m=x at t
    subst x
    rintro ⟨k,a⟩
    exact sinEntrada g a
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ultima t
    rintro ⟨k,u⟩
    obtain ⟨d,e,f⟩ := ultima u
    rw [← origen (par c) (par f)] at e
    exact ih b ⟨k,x,c,e⟩

end CadenaTecho
#print axioms CadenaTecho.clasificar
#print axioms CadenaTecho.uno
#print axioms CadenaTecho.cerrada
#print axioms CadenaTecho.separados
