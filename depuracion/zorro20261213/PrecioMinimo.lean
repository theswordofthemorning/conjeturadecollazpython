/- Cada cota de la forma 24n+17 que no es cierre determina
   un solo mínimo que alcanza por primera vez a un menor. -/
import SaltoMinimo
namespace PrecioMinimo
open TechoTerminal MinimosTecho SaltoMinimo PrimeraMarca FuenteTerminal
open PersistenciaTecho NacimientoTecho
variable {M x y n a s H : Nat}

theorem orden (p : Pierde M x) (q : Pierde M y) : y≤x := by
  apply Classical.byContradiction
  intro h
  have v := juntos p q
  obtain ⟨n,e,_⟩ := indice p
  obtain ⟨u,z,r,l⟩ := p
  have m := q.1
  have a := u.1
  have b := u.2.1
  have c := m.1
  have d := m.2.1
  have g := (limites r).2.2.1
  have f : ¬Red M x z := fun t => Nat.not_le.mpr l (u.2.2 _ t)
  have j : ¬Red M y x := fun t => h (m.2.2 _ t)
  have k : ¬Red M y z := fun t => h (Nat.le_trans (m.2.2 _ t) (Nat.le_of_lt l))
  by_cases t : Primera M y n
  · have i : ¬Primera M x n := fun w => j (misma t w (by omega) d (by omega) b)
    have o : ¬Primera M z n := fun w => k (misma t w (by omega) d g (by omega))
    exact f (otra e r b (by omega) i o)
  have i : Primera M x n := Classical.byContradiction fun w => j (otra e (.vuelta v) d b t w)
  have o : Primera M z n := Classical.byContradiction fun w =>
    k (otra e (.unir (.vuelta v) r) d (by omega) t w)
  exact f (misma i o (by omega) b g (by omega))

theorem unico (p : Pierde M x) (q : Pierde M y) : x=y :=
  Nat.le_antisymm (orden q p) (orden p q)

theorem menorDe (p : 0<x) (g : x≤M) :
    ∃ m, Red M x m ∧ ∀ y, Red M m y → m≤y := by
  obtain ⟨m,r,a⟩ := OctavaDoble.primero (P:=Red M x) (.base p g)
  exact ⟨m,r,fun y t => Nat.le_of_not_lt fun v => a y v (.unir r t)⟩

theorem pierdeMayor (r : Red (M+1) x y) (b : x≤M) (t : y<x)
    (g : ∀ z, Red M x z → x≤z) : Pierde M x := by
  have := (limites r).2.2.1
  exact ⟨⟨by omega,b,g⟩,y,r,t⟩

theorem precio (f : Fuente n s) (e : M=24*n+16) (v : ¬Cierre n)
    (r : Red M s x) (p : ∀ z, Red M x z → x≤z)
    (t : Red M (18*n+13) y) (q : ∀ z, Red M y z → y≤z) :
    Pierde M (max x y) := by
  have u : x≠y := by
    rintro rfl
    apply v
    subst M
    exact ⟨s,f,.unir r (.vuelta t)⟩
  have a := limites r
  have b := limites t
  have d : Red (M+1) x y := .unir
    (TramoTecho.puente (ampliar (Nat.le_succ _) (.vuelta r)) f (by omega))
    (ampliar (Nat.le_succ _) t)
  by_cases z : y<x
  · rw [show max x y=x by omega]
    exact pierdeMayor d a.2.2.2 z p
  rw [show max x y=y by omega]
  exact pierdeMayor (.vuelta d) b.2.2.2 (by omega) q

theorem existe (n : Nat) : (∃ m, Pierde (24*n+16) m) ↔ ¬Cierre n := by
  constructor
  · rintro ⟨m,p⟩
    obtain ⟨k,e,t⟩ := indice p
    rwa [show n=k by omega]
  intro v
  have f : Fuente n (PrioridadR.inicial (16*n+11)) := PrioridadR.selector _ (by omega)
  have := (valor f).2
  have := antes f
  obtain ⟨x,r,p⟩ := menorDe (M:=24*n+16) (x:=PrioridadR.inicial (16*n+11)) (by omega) (by omega)
  obtain ⟨y,t,q⟩ := menorDe (M:=24*n+16) (x:=18*n+13) (by omega) (by omega)
  exact ⟨_,precio f rfl v r p t q⟩

def Primero (H x : Nat) := (∃ y, Red H x y ∧ y<x) ∧
  ∀ L y, Red L x y → y<x → H≤L

theorem exacto (b : x≤M) : Primero (M+1) x ↔ Pierde M x := by
  constructor
  · rintro ⟨⟨y,r,v⟩,p⟩
    exact pierdeMayor r b v (fun z t => Nat.le_of_not_lt fun d =>
      Nat.not_succ_le_self M (p _ _ t d))
  rintro ⟨p,t⟩
  exact ⟨t,fun L y r d => Nat.lt_of_not_ge fun l =>
    Nat.not_le.mpr d (p.2.2 y (ampliar l r))⟩

theorem distinto (p : Primero H x) (q : Primero H y) (a : x<H) (b : y<H) : x=y := by
  cases H with
  | zero => omega
  | succ M => exact unico ((exacto (by omega : x≤M)).mp p) ((exacto (by omega : y≤M)).mp q)

end PrecioMinimo
#print axioms PrecioMinimo.unico
#print axioms PrecioMinimo.precio
#print axioms PrecioMinimo.existe
#print axioms PrecioMinimo.exacto
#print axioms PrecioMinimo.distinto
