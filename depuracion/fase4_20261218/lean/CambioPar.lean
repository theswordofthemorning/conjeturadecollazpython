import EmpatesPar
import IndicesPar

/- El parámetro de la segunda trayectoria es el mismo de la primera.
   Se permite llegar a estas dos progresiones desde fechas distintas. -/
namespace PrefijosPar
open Set
variable {p q n : ℕ}

noncomputable def indice (a : ℕ) (hp : p%2=1) (n : ℕ) (x : Serie) : ℕ := by
  classical
  exact if h : Binaria x then Nat.find (realiza a hp h n) else 0

theorem representa (a : ℕ) (hp : p%2=1) (n : ℕ) (x : Serie) (h : Binaria x) :
    Comun (registro a p (indice a hp n x)) x n := by
  classical
  rw [indice,dite_eq_left h]
  exact (Nat.find_spec (realiza a hp h n)).2

noncomputable def pareja (a b : ℕ) (hp : p%2=1) (hq : q%2=1) (n : ℕ) : Cambio n where
  lee x := registro b q (indice a hp n x)
  binario _ _ := binario _ _ _
  prefijo x y hx hy i hi := by
    rw [←paralelo a b hp hq]
    have u := representa a hp n x hx.1
    have v := representa a hp n y hy.1
    constructor
    · intro e j h
      rw [u j (h.trans hi),v j (h.trans hi),e j h]
    · intro e j h
      rw [←u j (h.trans hi),←v j (h.trans hi),e j h]

theorem mismo_parametro (a b : ℕ) (hp : p%2=1) (hq : q%2=1) (t : ℕ)
    {x : Serie} (h : Camino n x) (v : Comun x (registro a p t) n) :
    Comun ((pareja a b hp hq n).lee x) (registro b q t) n := by
  apply (paralelo a b hp hq _ _ _).mp
  intro j l
  rw [representa a hp n x h.1 j l,v j l]

def alcanzadas (n a p b q : ℕ) (suelo : Serie) (g w : ℤ) :=
  {x : Serie | Admitido n suelo x ∧ x n = w ∧
    ∃ t, Comun x (registro a p t) n ∧
      ∃ j, j ≤ n ∧ g + registro a p t j = registro b q t j}

theorem cota (n a b : ℕ) (hp : p%2=1) (hq : q%2=1) (suelo : Serie) (g w : ℤ) :
    (alcanzadas n a p b q suelo g w).ncard ≤ (superiores n suelo (w+g)).ncard := by
  refine le_trans ?_ (perdidas (pareja a b hp hq n) suelo g w)
  apply Set.ncard_le_ncard _ ((finitos n).subset (fun _ h => h.1.1))
  rintro x ⟨h,e,t,u,j,l,r⟩
  refine ⟨h,e,j,l,?_⟩
  rw [brecha,u j l,mismo_parametro a b hp hq t h.1 u j l,r,sub_self]

#print axioms mismo_parametro
#print axioms cota
end PrefijosPar
