import CodexBPliegue

/- Codex B · Los tres orígenes posibles de una frontera entre consecutivos.
   Cada uno por separado obliga a perder la variación binaria. -/
namespace CodexBTresRestos
open Auditoria CodexBPliegue Filter
noncomputable section
variable {f : ℕ → ℝ}

def Impar (f : ℕ → ℝ) : Prop := ∀ n, f (3*n+2)=f (2*n+1)
def centro (f : ℕ → ℝ) (n : ℕ) := f (3*n+1)
def triple (f : ℕ → ℝ) (n : ℕ) := f (3*n)
def Fila (f : ℕ → ℝ) (r : ℕ) :=
  Casi (fun n=>f (3*n+r)) (fun n=>f (3*n+r+1))

theorem par_triple (p : Par f) : Par (triple f) := by
  intro n
  unfold triple
  rw [show 3*(2*n)=2*(3*n) by omega,p]

theorem uno (p : Par f) (h : Fila f 1) : Arbol (centro f) := by
  apply Casi.reunir (m:=2) (by decide)
  intro r l
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · have e := Casi.restricta h (by decide : 0<2) 0
    have a (n : ℕ) : f (3*(2*n+0)+1+1) = f (3*n+1) := by
      rw [show 3*(2*n+0)+1+1=2*(3*n+1) by omega,p]
    simpa only [centro,a,show ∀n:ℕ, (2*n+0)/2=n by intro n;omega] using e
  · have a (n : ℕ) : f (3*(2*n+1)+1)=f (3*n+1+1) := by
      rw [show 3*(2*n+1)+1=2*(3*n+1+1) by omega,p]
    simp only [centro,a,show ∀n:ℕ, (2*n+1)/2=n by intro n;omega]
    exact Casi.simetria h

theorem cero (p : Par f) (o : Impar f) (h : Fila f 0) : Arbol f := by
  have so : Casi (fun n=>triple f (2*n+1)) (fun n=>f (2*n+1)) := by
    have a (n : ℕ) : f (3*(2*n+1)+0+1)=f (2*n+1) := by
      rw [show 3*(2*n+1)+0+1=2*(3*n+2) by omega,p,o]
    have e := Casi.restricta h (by decide : 0<2) 1
    simpa only [triple,a,add_zero] using e
  have s := dobles (par_triple p) p so
  have eq : Casi f (fun n=>f (2*n/3)) := by
    apply Casi.reunir (m:=3) (by decide)
    intro r l
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · have a (n : ℕ) : f (2*(3*n+0)/3)=f n := by
        rw [show 2*(3*n+0)/3=2*n by omega,p]
      simp only [a]
      exact s
    · have a (n : ℕ) : f (2*(3*n+1)/3)=f n := by
        rw [show 2*(3*n+1)/3=2*n by omega,p]
      simp only [a]
      exact (Casi.simetria h).cadena s
    · exact Casi.exacta (fun n=>by rw [show 2*(3*n+2)/3=2*n+1 by omega,o])
  apply binario p
  refine pliega (q:=fun n=>2*n/3) eq (by intro n;omega) ?_
  filter_upwards [eventually_ge_atTop 8] with n l
  omega

theorem dos (p : Par f) (o : Impar f) (h : Fila f 2) : Arbol (triple f) := by
  have w : Casi (fun n=>f (2*n+1)) (fun n=>triple f (n+1)) := by
    unfold Fila at h
    unfold Impar at o
    simpa only [o,triple,show ∀ n:ℕ, 3*n+2+1=3*(n+1) by intro n;omega] using h
  have t := par_triple p
  have s : Casi (fun n=>triple f (3*n)) (triple f) := by
    apply antes
    have v := w.restricta (by decide : 0<3) 2
    have x := w.restricta (by decide : 0<2) 1
    have a (n : ℕ) : f (2*(3*n+2)+1) = f (2*(2*n+1)+1) := by
      rw [show 2*(3*n+2)+1=3*(2*n+1)+2 by omega,o]
    have b (n : ℕ) : triple f (2*n+1+1)=triple f (n+1) := by
      rw [show 2*n+1+1=2*(n+1) by omega,t]
    simp only [a,show ∀ n:ℕ, 3*n+2+1=3*(n+1) by intro n;omega] at v
    simp only [b] at x
    exact v.simetria.cadena x
  have eq : Casi (triple f) (fun n=>triple f ((3*n+3)/4)) := by
    apply Casi.reunir (m:=4) (by decide)
    intro r l
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
    · have a (n : ℕ) : triple f (4*n+0)=triple f n := by
        rw [show 4*n+0=2*(2*n) by omega,t,t]
      simp only [a,show ∀ n:ℕ, (3*(4*n+0)+3)/4=3*n by intro n;omega]
      exact s.simetria
    · have v := w.restricta (by decide : 0<4) 0
      have x := w.restricta (by decide : 0<3) 0
      have a (n : ℕ) : f (2*(4*n+0)+1)=f (2*(3*n+0)+1) := by
        rw [←o,show 3*(4*n+0)+2=2*(2*(3*n+0)+1) by omega,p]
      simp only [a] at v
      simp only [add_zero] at v
      simp only [add_zero] at x
      simp only [show ∀ n:ℕ, (3*(4*n+1)+3)/4=3*n+1 by intro n;omega]
      exact v.simetria.cadena x
    · have v := w.restricta (by decide : 0<3) 1
      have a (n : ℕ) : triple f (4*n+2)=f (2*(3*n+1)+1) := by
        rw [show 4*n+2=2*(2*n+1) by omega,t]
        unfold triple
        rw [show 3*(2*n+1)=2*(3*n+1)+1 by omega]
      simp only [a,show ∀ n:ℕ, (3*(4*n+2)+3)/4=3*n+1+1 by intro n;omega]
      exact v
    · have v := w.restricta (by decide : 0<4) 2
      have a (n : ℕ) : f (2*(4*n+2)+1)=f (2*n+1) := by
        rw [←o,show 3*(4*n+2)+2=2*(2*(3*n+2)) by omega,p,p,o]
      simp only [a] at v
      simp only [show ∀ n:ℕ, (3*(4*n+3)+3)/4=3*(n+1) by intro n;omega]
      exact (v.simetria.cadena w).cadena (desplaza s).simetria
  apply binario t
  refine pliega (q:=fun n=>(3*n+3)/4) eq (by intro n;omega) ?_
  filter_upwards [eventually_ge_atTop 8] with n l
  omega

end
end CodexBTresRestos
#print axioms CodexBTresRestos.cero
#print axioms CodexBTresRestos.uno
#print axioms CodexBTresRestos.dos
