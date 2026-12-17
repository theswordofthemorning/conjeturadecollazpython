/- Componente que une p_n=d_k a p_k bajo c_n−1 cuando k es bueno. -/
import DosPrecios
namespace PuentePrecio
open VecinasPrefijo TerminalesHuella TechoTerminal FuenteTerminal MinimosTecho
open NacimientoTecho PrecioMinimo FlechaLocal SaltoMinimo DosPrecios
variable {n k x y : Nat}

def Dentro (k x : Nat) :=
  x=18*k+13 ∨ x=24*k+17 ∨ x=16*k+11 ∨ 3*x+1=4*(16*k+11)

theorem terminalP (u : k%3≠0) : Terminal (16*k+11) :=
  (clase (by omega)).mpr (Or.inr ⟨by omega,_,FuenteTerminal.marca k,by omega⟩)

theorem deT (u : k%9≠8) (h : 3*x+1=4*(16*k+11)) (b : Baja x y) :
    y=16*k+11 := by
  rcases b with ⟨a,_⟩|⟨_,_,a⟩|⟨a,_⟩|⟨_,_,_,F,d,w⟩
  · omega
  · omega
  · omega
  clear u
  have g : FinImpar x (2*(16*k+11)+1) :=
    ⟨1,(x+1)/2,by omega,by omega,by omega⟩
  have := TerminalesHuella.unico d g
  omega

theorem estable (e : 9*k+1=8*n) (u : Buena k)
    (v : x≤24*n+16) (b : Baja x y) : Dentro k x ↔ Dentro k y := by
  unfold Buena at u
  constructor
  · rintro (rfl|rfl|rfl|h)
    · rw [show 18*k+13=16*n+11 by omega] at b
      exact False.elim (terminalP (k:=n) (by omega) _ b)
    · rcases b with ⟨a,_⟩|⟨_,_,a⟩|⟨_,a⟩|⟨_,_,_,F,d,w⟩
      · omega
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      have g : FinImpar (24*k+17) (36*k+27) :=
        ⟨1,12*k+9,by omega,by omega,by omega⟩
      have := TerminalesHuella.unico d g
      omega
    · exact False.elim (terminalP u.1 _ b)
    exact Or.inr (Or.inr (Or.inl (deT u.2 h b)))
  intro d
  clear u
  unfold Dentro at *
  rcases b with b|b|b|b <;> omega

theorem conserva (e : 9*k+1=8*n) (u : Buena k)
    (r : Red (24*n+16) x y) : Dentro k x ↔ Dentro k y := by
  induction r with
  | base => exact Iff.rfl
  | baja _ v b => exact estable e u v b
  | vuelta _ ih => exact ih.symm
  | unir _ _ i j => exact i.trans j

theorem llega (e : 9*k+1=8*n) :
    Red (24*n+16) (16*n+11) (16*k+11) := by
  rw [show 16*n+11=18*k+13 by omega]
  exact .unir (.vuelta (.baja (by omega) (by omega) (ramaD k)))
    (.baja (by omega) (by omega) (ramaR k))

theorem menor (e : 9*k+1=8*n) (u : Buena k) :
    Menor (24*n+16) (16*n+11) (16*k+11) := by
  refine ⟨llega e,fun y r => ?_⟩
  have d := (conserva e u r).mp (Or.inr (Or.inr (Or.inl rfl)))
  unfold Dentro at d
  omega

end PuentePrecio
#print axioms PuentePrecio.estable
#print axioms PuentePrecio.conserva
#print axioms PuentePrecio.llega
#print axioms PuentePrecio.menor
