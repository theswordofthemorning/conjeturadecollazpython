/- Los dos padres de T inducen medidas marginales exactas sobre
   cualquier nivel ternario. No se presume independencia. -/
import RelojMinimos
namespace ConteoTernario
open TiempoTecho
variable {N : Nat} {f : Nat → Nat}

def Periodica (f : Nat → Nat) (N : Nat) := ∀ i, f (N+i)=f i

theorem girar (p : Periodica f N) (k : Nat) :
    suma (fun i => f (k+i)) N=suma f N := by
  have y := CapasPrefijos.partir f k N
  rw [Nat.add_comm k,CapasPrefijos.partir] at y
  simp only [p _] at y
  change suma f N+suma f k=suma f k+suma (fun i => f (k+i)) N at y
  omega

theorem doble (p : Periodica f N) : Periodica (fun i => f (2*i)) N := by
  intro i
  change f (2*(N+i))=f (2*i)
  rw [show 2*(N+i)=N+(N+2*i) by omega,p _,p _]

theorem marginal (p : Periodica f N) (b : N%2=1) :
    suma (fun i => f (2*i)) N=suma f N ∧
    suma (fun i => f (2*i+1)) N=suma f N := by
  have y := MasaParidades.separar f N
  have s : suma f (2*N)=suma f N+suma f N := by
    rw [Nat.two_mul,CapasPrefijos.partir,girar p]
  rw [s] at y
  have g := girar (doble p) (N/2+1)
  have l (i : Nat) : f (2*(N/2+1+i))=f (2*i+1) := by
    rw [show 2*(N/2+1+i)=N+(2*i+1) by omega,p _]
  simp only [l] at g
  omega

theorem triple (p : Periodica f N) : suma f (3*N)=3*suma f N := by
  rw [show 3*N=N+N+N by omega,CapasPrefijos.partir,girar p,
    CapasPrefijos.partir,girar p]
  omega

def rama (f : Nat → Nat) (i : Nat) := if i%3=2 then f ((2*i-1)/3) else 0

theorem impar (f : Nat → Nat) (N : Nat) :
    suma (rama f) (3*N)=suma (fun i => f (2*i+1)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.mul_succ,suma,suma,suma,suma,ih]
    simp only [rama,if_neg (by omega : 3*N%3≠2),if_neg (by omega : (3*N+1)%3≠2),
      if_pos (by omega : (3*N+2)%3=2),show (2*(3*N+2)-1)/3=2*N+1 by omega,Nat.add_zero]

theorem ramas (f g : Nat → Nat) (p : Periodica f N) (s : Periodica g N) (b : N%2=1) :
    suma (fun i => f (2*i)+rama g i) (3*N)=3*suma f N+suma g N := by
  rw [SumaParidades.adicion,triple (doble p),(marginal p b).1,impar,(marginal s b).2]

end ConteoTernario
#print axioms ConteoTernario.girar
#print axioms ConteoTernario.marginal
#print axioms ConteoTernario.ramas
