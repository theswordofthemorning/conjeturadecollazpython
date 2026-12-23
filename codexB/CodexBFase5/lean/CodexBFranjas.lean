import CodexBEscala

/- Codex B · Separación de las alturas de salida. En el último intervalo
   coinciden los restos de la reducción de fase 2, con una excepción adicional. -/
namespace CodexBFranjas
open Salidas CodexBVisita CodexBFila CodexBPrimerExceso CodexBTechoFisico
open CodexBPermanencia CodexBFinito CodexBEscala
variable {x n b z y t : ℕ}

/-- Si x no era el origen de la salida agregada, n alcanza su salida previa.
    Entonces toda la ruta de n anterior a esa salida está por encima de x. -/
theorem viejo (h : Fila n) (p : Asocia n x) :
    (∃ y, Lider (2*n-1) y x ∧ Sale (2*n-1) n y) ∨
    Lider (2*n-1) (2*n) x := by
  obtain ⟨_,⟨y,a⟩,f⟩ := p
  by_cases r : y=2*n
  · subst y
    exact Or.inr a
  have k : n%3=1 := h
  have q := retorno (rival a f (by omega)).1
  rw [show 2*n-1+1=2*n by omega,show T (2*n)=n by simp [T]] at q
  exact Or.inl ⟨_,a,q⟩

theorem corta (q : Sale b z y) (l : z≤b) : Sale b (T z) y := by
  cases q with
  | fuera _ => omega
  | dentro _ k => exact k

theorem exc (a : Lider b y x) (r : Sale b z y) (l : 0<z) : x≤z :=
  le_of_not_gt (fun q=>a.2.2.2 _ l q r)

theorem superior (t : ℕ) (r : t%4≠3) : G (9*t+4) ≤ 8*t+3 := by
  let n := 9*t+4
  have k : Fila n := by unfold Fila n;omega
  have z := asociado k
  obtain ⟨c,f,j⟩ := primero t
  rcases viejo k z with ⟨y,h,a⟩|w
  · have g := corta a (by unfold n;omega)
    by_cases v : n%2=0
    · have u := exc h g (show 0<T n by unfold T n;split <;> omega)
      have q : T n≤8*t+3 := by unfold T;unfold n at *;split <;> omega
      exact u.trans q
    have u := corta g (show T n≤2*n-1 by unfold T;unfold n at *;split <;> omega)
    have q : 0<T (T n) ∧ T (T n)≤8*t+3 := by
      unfold T
      unfold n at *
      split_ifs <;> omega
    exact (exc h u q.1).trans q.2
  apply exc w _ (by omega : 0<8*t+3)
  apply Sale.dentro (by unfold n;omega)
  rw [c]
  apply Sale.dentro (by unfold n;omega)
  rw [f]
  exact Sale.fuera (by unfold n;omega)

/-- En resto cero módulo 3, 8t+3 no admite entrada más baja.
    El posible antecesor par de 8t+3 no mejora el origen. -/
theorem larga (t : ℕ) (m : t%3=0) (r : t%4≠3) :
    G (9*t+4)=8*t+3 := by
  obtain ⟨a,b,c⟩ := primero t
  let n := 9*t+4
  have k : Fila n := by unfold Fila n;omega
  have ac : Lider (2*n-1) (2*n) (8*t+3) := by
    refine ⟨by omega,by unfold n;omega,?_,?_⟩
    · apply Sale.dentro (by unfold n;omega)
      rw [a]
      apply Sale.dentro (by unfold n;omega)
      rw [b]
      exact Sale.fuera (by unfold n;omega)
    intro z _ l s
    obtain ⟨i,h,q⟩ := hasta s
    have v : T (12*t+5)=2*n := b
    obtain ⟨_,j,w⟩ := camino h q (by unfold n;omega) (by unfold n;omega) (by omega) v
    obtain ⟨d,u,_⟩ := camino j w (by omega) (by unfold n;omega) (by omega) a
    have y : CodexBIdentidad.owner (8*t+3)=8*t+3 := tres (by omega)
    have p := CodexBIdentidad.least (v:=8*t+3) (y:=z) ⟨d,u⟩
    omega
  have e : ¬Activo (2*n) (8*t+3) := by
    rintro ⟨y,_,_,s,f⟩
    have u := CodexBPrimerExceso.despues ac.2.2.1 (by omega) s
    have d := corta u le_rfl
    rw [show T (2*n)=n by simp [T]] at d
    have g := corta d (by omega)
    by_cases v : n%2=0
    · have h : 0<T n ∧ T n<8*t+3 := by unfold T;unfold n at *;split <;> omega
      exact f _ h.1 h.2 g
    have h : 0<T (T n) ∧ T (T n)<8*t+3 := by unfold T;unfold n at *;split_ifs <;> omega
    exact f _ h.1 h.2 (corta g (by unfold T;unfold n at *;split <;> omega))
  exact coincide k ⟨_,ac⟩ e

theorem tres_zonas (a : Fila n) :
    (3*G n+1=4*n) ∨ (G n=n ∧ n%36=31) ∨ 9*G n+5≤8*n := by
  let k := (n-1)/3
  have p : n%3=1 := a
  have e : 3*k+1=n := by unfold k;omega
  by_cases h : k%3=1
  · let t := k/3
    have d : 9*t+4=n := by unfold t;omega
    by_cases g : t%4=3
    · have l := rama t g
      rw [d] at l
      exact Or.inr (Or.inl ⟨l,by omega⟩)
    have l := superior t g
    rw [d] at l
    exact Or.inr (Or.inr (by omega))
  have l := recta k h
  rw [e] at l
  exact Or.inl (by omega)

theorem nacimiento (a : Admite x) (p : x%4=1) :
    ∃ n, Asocia n x ∧ 4*n=3*x+1 := by
  have h := a.2
  have k : x/4%3≠1 := by omega
  have g := recta (x/4) k
  rw [show 4*(x/4)+1=x by omega] at g
  exact ⟨_,(aplica (by unfold Fila;omega : Fila (3*(x/4)+1))).mp g,by omega⟩

theorem treinta_y_uno (p : x%36=31) : Asocia x x := by
  have h := rama (x/9) (by omega)
  rw [show 9*(x/9)+4=x by omega] at h
  exact (aplica (by unfold Fila;omega : Fila x)).mp h

theorem ultimo (h : Asocia n x) (p : x%4≠1) (q : x%36≠31) : 9*x+5≤8*n := by
  have k := tres_zonas h.1
  rw [(aplica h.1).mpr h] at k
  omega

end CodexBFranjas

#print axioms CodexBFranjas.superior
#print axioms CodexBFranjas.larga
#print axioms CodexBFranjas.tres_zonas
#print axioms CodexBFranjas.nacimiento
#print axioms CodexBFranjas.treinta_y_uno
#print axioms CodexBFranjas.ultimo
