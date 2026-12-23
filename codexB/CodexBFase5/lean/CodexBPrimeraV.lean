import CodexBAlturaClasica

/- Codex B · Dos brazos que entran por primera vez en la V no
   tuvieron ningún encuentro anterior, incluso con relojes libres. -/
namespace CodexBPrimeraV
open IgualdadIdentitaria CodexBVertice CodexBAlturaClasica
variable {x y i j m n a b v : ℕ}

def Brazo (v a x n : ℕ) :=
  camino n x=a ∧ paso a=v ∧ ∀ i≤n, camino i x≠v

def Unico (x y m n : ℕ) :=
  ∀ i≤m, ∀ j≤n, camino i x=camino j y → i=m ∧ j=n

def Par (v x y m n : ℕ) :=
  Brazo v (2*v) x m ∧ Brazo v (impar v) y n ∧ Unico x y (m+1) (n+1)

theorem extremo (p : Brazo v a x m) : camino (m+1) x=v := by
  rw [camino_mas_uno,p.1,p.2.1]

theorem igual (e : camino i x=camino j y) (k : ℕ) :
    camino (i+k) x=camino (j+k) y := by rw [camino_suma,camino_suma,e]

theorem orden (p : Brazo v a x m) (q : Brazo v b y n)
    (l : i≤m+1) (e : camino i x=camino j y) : n+1≤j+(m+1-i) := by
  by_contra! h
  have u := igual e (m+1-i)
  rw [Nat.add_sub_of_le l,extremo p] at u
  exact q.2.2 _ (by omega) u.symm

theorem primera (p : Brazo v a x m) (q : Brazo v b y n) (t : a≠b) :
    Unico x y (m+1) (n+1) := by
  intro i h j g e
  have f := orden p q h e
  have u := orden q p g e.symm
  by_cases l : i=m+1
  · omega
  have r := igual e (m-i)
  rw [show i+(m-i)=m by omega,show j+(m-i)=n by omega,p.1,q.1] at r
  contradiction

theorem par (h : EsV v) (p : Brazo v (2*v) x m) (q : Brazo v (impar v) y n) :
    Par v x y m n :=
  ⟨p,q,primera p q (by unfold EsV impar at *;omega)⟩

theorem clasica (p : Par v x y m n) :
    camino m x=2*v ∧ camino n y=impar v ∧ camino (m+1) x=v ∧ camino (n+1) y=v ∧
    Unico x y (m+1) (n+1) := ⟨p.1.1,p.2.1.1,extremo p.1,extremo p.2.1,p.2.2⟩

theorem necesarios (h : EsV v) (p : camino m x=2*v) (q : camino n y=impar v)
    (g : Unico x y (m+1) (n+1)) : Par v x y m n := by
  have f : paso (2*v)=v := by rw [paso_par (by omega)];omega
  have u : paso (impar v)=v := by rw [paso_impar (brazos h).1,←(brazos h).2.1]
  refine ⟨⟨p,f,?_⟩,⟨q,u,?_⟩,g⟩
  · intro i l e
    have r := g i (by omega) (n+1) le_rfl (by rw [camino_mas_uno,q,u,e])
    omega
  intro j l e
  have r := g (m+1) le_rfl j (by omega) (by rw [camino_mas_uno,p,f,e])
  omega

end CodexBPrimeraV

#print axioms CodexBPrimeraV.primera
#print axioms CodexBPrimeraV.clasica
#print axioms CodexBPrimeraV.necesarios

