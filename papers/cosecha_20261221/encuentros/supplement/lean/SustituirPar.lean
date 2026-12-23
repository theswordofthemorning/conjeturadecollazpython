import PrefijosPar

/- Desde la primera ventaja máxima hasta el primer empate se usa el
   incremento del otro camino. La ganancia en el total codifica el máximo. -/
namespace PrefijosPar
variable {n i : ℕ} {x y b : Serie} {g : ℤ} {f : Cambio n}
variable (c : Corte f g x)

def injerto (j : ℕ) :=
  if j ≤ c.a then x j else if j ≤ c.v then f.lee x j + c.h - g else x j + c.h

theorem antes (p : i ≤ c.a) : injerto c i = x i := if_pos p
theorem dentro (p : c.a ≤ i) (q : i ≤ c.v) :
    injerto c i = f.lee x i + c.h - g := by
  rcases p.eq_or_lt with e|e
  · subst i
    rw [antes c le_rfl]
    have h := c.marca
    unfold brecha at h
    omega
  · rw [injerto,if_neg (by omega),if_pos q]

theorem despues (p : c.v ≤ i) : injerto c i = x i + c.h := by
  have a := c.orden
  rcases p.eq_or_lt with e|e
  · subst i
    rw [dentro c a le_rfl]
    have h := c.empate
    unfold brecha at h
    omega
  · rw [injerto,if_neg (by omega),if_neg (by omega)]

theorem crece (i : ℕ) : x i ≤ injerto c i := by
  have h := c.maximo c.v le_rfl
  rw [c.empate] at h
  by_cases u : i ≤ c.a
  · rw [antes c u]
  by_cases v : i ≤ c.v
  · rw [dentro c (by omega) v]
    have a := c.maximo i v
    unfold brecha at a
    omega
  rw [despues c (by omega)]
  omega

theorem valida (p : Camino n x) : Camino n (injerto c) := by
  refine ⟨⟨(antes c (Nat.zero_le _)).trans p.1.1,?_⟩,?_⟩
  · intro j
    have h := p.1.2 j
    by_cases a : j+1 ≤ c.a
    · rw [antes c a,antes c (by omega)]
      exact h
    by_cases v : j+1 ≤ c.v
    · rw [dentro c (by omega) v,dentro c (by omega) (by omega)]
      have q := (f.binario x p).2 j
      omega
    rw [despues c (by omega),despues c (by omega)]
    omega
  · intro j u
    rw [despues c (c.fin.trans u),despues c c.fin,p.2 j u]

theorem nueva (p : Admitido n b x) : Admitido n b (injerto c) :=
  ⟨valida c p.1,fun j h => (p.2 j h).trans (crece c j)⟩

theorem mayor (p : Camino n x) : x n+g ≤ injerto c n := by
  rw [despues c c.fin]
  have h := c.maximo 0 (Nat.zero_le _)
  rw [brecha,p.1.1,(f.binario x p).1] at h
  omega

theorem misma_marca {d : Corte f g y}
    (p : Camino n x) (q : Camino n y) (e : injerto c = injerto d)
    (s : c.h = d.h) : c.a ≤ d.a := by
  by_contra! h
  have a : Comun x y d.a := by
    intro j l
    rw [←antes c (l.trans h.le),←antes d l,e]
  have b := (f.prefijo x y p q d.a (d.orden.trans d.fin)).mp a
  have t := c.anterior d.a h
  rw [brecha,a _ le_rfl,b _ le_rfl,s] at t
  exact (ne_of_lt t) d.marca

theorem mismo_empate {d : Corte f g y}
    (p : Camino n x) (q : Camino n y) (e : injerto c = injerto d)
    (s : c.h = d.h) (r : c.a = d.a) : c.v ≤ d.v := by
  by_contra! h
  have a : Comun x y d.a := by
    intro j l
    rw [←antes c (by omega),←antes d l,e]
  have b := (f.prefijo x y p q d.a (d.orden.trans d.fin)).mp a
  have w : Comun (f.lee x) (f.lee y) d.v := by
    intro j l
    by_cases z : j ≤ d.a
    · exact b j z
    have m := congrFun e j
    rw [dentro c (by omega) (by omega),dentro d (by omega) l,s] at m
    omega
  have u := (f.prefijo x y p q d.v d.fin).mpr w
  have t := c.primero d.v h
  rw [brecha,u _ le_rfl,w _ le_rfl] at t
  exact t d.empate

theorem recupera {d : Corte f g y} (p : Camino n x) (q : Camino n y)
    (z : x n = y n) (e : injerto c = injerto d) : x=y := by
  have s : c.h = d.h := by
    have t := congrFun e n
    rw [despues c c.fin,despues d d.fin,z] at t
    omega
  have r := Nat.le_antisymm (misma_marca c p q e s) (misma_marca d q p e.symm s.symm)
  have v := Nat.le_antisymm (mismo_empate c p q e s r)
    (mismo_empate d q p e.symm s.symm r.symm)
  have a : Comun x y c.a := by
    intro j l
    rw [←antes c l,←antes d (by omega),e]
  have b := (f.prefijo x y p q c.a (c.orden.trans c.fin)).mp a
  have w : Comun (f.lee x) (f.lee y) c.v := by
    intro j l
    by_cases t : j ≤ c.a
    · exact b j t
    have m := congrFun e j
    rw [dentro c (by omega) l,dentro d (by omega) (by omega),s] at m
    omega
  have u := (f.prefijo x y p q c.v c.fin).mpr w
  funext j
  by_cases t : j ≤ c.v
  · exact u j t
  have m := congrFun e j
  rw [despues c (by omega),despues d (by omega),s] at m
  omega

#print axioms PrefijosPar.nueva
#print axioms PrefijosPar.mayor
#print axioms PrefijosPar.recupera
end PrefijosPar
