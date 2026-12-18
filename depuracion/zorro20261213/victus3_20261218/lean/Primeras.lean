import Std

/-! Para cualquier sucesión funcional, incluidas las que vuelven al inicio.
El reloj se puede especializar a la transformación en los impares. -/
namespace Primeras

def paso (s : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | d+1, n => paso s d (s n)

variable {s : Nat → Nat} {x y z n i j d b h m : Nat}

theorem suma (s : Nat → Nat) (i j x : Nat) :
    paso s (i+j) x = paso s j (paso s i x) := by
  induction i generalizing x with
  | zero => simp [paso]
  | succ i ih => rw [Nat.succ_add, paso, ih, paso]

def Primera (s : Nat → Nat) (x z d : Nat) :=
  paso s d x = z ∧ ∀ i, i < d → paso s i x ≠ z
def Llega (s : Nat → Nat) (x z : Nat) := ∃ i, paso s i x = z

-- A una misma fecha sólo se descarta una fuente en la órbita de z.
theorem unica {a c : Nat} (hx : paso s d x = z) (hy : paso s d y = z)
    (lx : paso s a z = x) (ly : paso s c z = y) : x = y := by
  calc
    x = paso s a (paso s d (paso s c z)) := by rw [ly,hy,lx]
    _ = paso s c (paso s d (paso s a z)) := by
      simp only [← suma]
      congr 1
      omega
    _ = y := by rw [lx,hx,ly]

theorem orden (px : Primera s x z d) (py : Primera s y z d)
    (ny : ¬ Llega s z y) (xy : paso s i x = y) : x = y := by
  by_cases e : i = 0
  · subst i
    exact xy
  by_cases c : d ≤ i
  · exfalso
    apply ny
    refine ⟨i-d, ?_⟩
    rw [← px.1, ← suma, Nat.add_sub_of_le c, xy]
  exfalso
  apply py.2 (d-i) (by omega)
  rw [← xy, ← suma, Nat.add_sub_of_le (by omega : i ≤ d), px.1]

theorem disjuntas (px : Primera s x z d) (py : Primera s y z d)
    (nx : ¬ Llega s z x) (ny : ¬ Llega s z y)
    (ax : paso s i n = x) (ay : paso s j n = y) : x = y := by
  by_cases c : i ≤ j
  · apply orden px py ny (i := j-i)
    rw [← ax, ← suma, Nat.add_sub_of_le c, ay]
  symm
  apply orden py px nx (i := i-j)
  rw [← ay, ← suma, Nat.add_sub_of_le (by omega : j ≤ i), ax]

def Entrada (s : Nat → Nat) (b x z : Nat) :=
  ∃ i, paso s i x = z ∧ z ≤ b ∧ ∀ j, j < i → b < paso s j x
def Alto (s : Nat → Nat) (b h x : Nat) :=
  ∀ i, i < h → b < paso s i x

-- La equivalencia incluye la ausencia de entrada.
theorem misma_celda (a : Alto s b h x) (e : paso s h x = y) :
    Entrada s b x z ↔ Entrada s b y z := by
  constructor
  · rintro ⟨i,eq,le,p⟩
    have hi : h ≤ i := by
      apply Classical.byContradiction
      intro c
      have lt := a i (by omega)
      omega
    refine ⟨i-h, ?_, le, ?_⟩
    · rw [← e, ← suma, Nat.add_sub_of_le hi, eq]
    intro j hj
    rw [← e, ← suma]
    exact p _ (by omega)
  rintro ⟨i,eq,le,p⟩
  refine ⟨h+i, by rw [suma,e,eq], le, ?_⟩
  intro j hj
  by_cases c : j < h
  · exact a j c
  have u := p (j-h) (by omega)
  rw [← e, ← suma, Nat.add_sub_of_le (by omega : h ≤ j)] at u
  exact u

-- Si x visita z en j ≤ d+1 y se encuentra con m en (i,h) ≤ d,
-- basta permitir 3d+1 pasos inversos desde el futuro de z.
theorem traslado (v : paso s j x = z) (u : paso s i x = paso s h m)
    (a : j ≤ d+1) (c : i ≤ d) (r : h ≤ d) :
    ∃ l ≤ 3*d+1, paso s l m = paso s d z := by
  refine ⟨h+(j+d-i),by omega,?_⟩
  rw [suma, ← u, ← suma, Nat.add_sub_of_le (by omega : i ≤ j+d), suma s j, v]

-- El candidato es un miembro de la misma clase incluso antes de coincidir
-- con el mínimo real.
theorem visible (v : paso s j x = z) (l : paso s i m = paso s d z) :
    paso s (j+d) x = paso s i m := by rw [suma,v,l]

-- Eliminar una vuelta final de longitud mínima p: una visita en d
-- que no es primera pasa por z en d-p, y a la inversa.
theorem quitar_vuelta {p : Nat} (v : paso s d x = z) (pp : 0 < p)
    (u : paso s p z = z) (c : ∀ j, 0 < j → j < p → paso s j z ≠ z) :
    ¬ Primera s x z d ↔ p ≤ d ∧ paso s (d-p) x = z := by
  constructor
  · intro f
    have existe : ∃ j, j < d ∧ paso s j x = z := by
      apply Classical.byContradiction
      intro no
      exact f ⟨v,fun j hj e => no ⟨j,hj,e⟩⟩
    obtain ⟨j,hj,e⟩ := existe
    let rec ult (ppos : 0 < p) (i : Nat) (hi : i < d) (w : paso s i x = z) :
        p ≤ d ∧ paso s (d-p) x = z := by
      by_cases t : i+p < d
      · have w' : paso s (i+p) x = z := by rw [suma,w,u]
        exact ult ppos (i+p) t w'
      have back : paso s (d-i) z = z := by
        rw [← w, ← suma, Nat.add_sub_of_le (by omega : i ≤ d), v,w]
      have r : p ≤ d-i := by
        apply Classical.byContradiction
        intro no
        exact c (d-i) (by omega) (by omega) back
      exact ⟨by omega, by rw [show d-p = i by omega, w]⟩
    termination_by d-i
    decreasing_by omega
    exact ult pp j hj e
  rintro ⟨hp,hx⟩ pr
  exact pr.2 _ (by omega : d-p < d) hx

end Primeras
#print axioms Primeras.unica
#print axioms Primeras.disjuntas
#print axioms Primeras.misma_celda
#print axioms Primeras.traslado
#print axioms Primeras.visible
#print axioms Primeras.quitar_vuelta
