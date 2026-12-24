import CodexBAvocetasNingunPeriodoConTritosLibres

/- Codex B · R837 · Avocetas. En el argumento de R635 se puede elegir el período y la dirección antes de la tabla. Para fijar una ventana sólo se necesitan finitas ecuaciones. -/
namespace CodexBAvocetasSoloSeUsanFinitasEscalas
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasTriangulo
open CodexBAvocetasEscalas CodexBAvocetasRitmo
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)

open CodexBAvocetasVentana (restringe)

def Hasta (n m B : ℕ) (F : Tabla) :=
  ∀ s≤B, Mixta s → ∀ i<s, lee n F (s*m) i=false

variable {a : Escalas} {n m A B X R Y N u v : ℕ} {F : Tabla} {f : Fila} {l : List ℕ}

theorem ley (q : Preparadas n m A a) (u₀ : 0<m)
    (b₀ : ∀ j≤n, a j≤R) (h : Hasta n m B F) (x₀ : X*R≤B) (p : Mixta X) :
    Nula (por X (saltos n a)) (tras (X*inicio n a) (F n)) (X*A) := by
  apply queda q.1
  intro j t i u
  obtain ⟨s,e,z,r⟩ := q.2.2 j t
  rw [r,←mul_assoc]
  have l : s≤R := (Nat.le_mul_of_pos_right _ u₀).trans (by rw [←r];exact b₀ j t)
  exact h (X*s) ((Nat.mul_le_mul_left X l).trans x₀) (producto p e) i (u.trans_le (Nat.mul_le_mul_left X z))

theorem ventana (q : Preparadas n m A a) (u₀ : 0<m)
    (b₀ : ∀ j≤n, a j≤R) (h : Hasta n m B F) (x₀ : X*R≤B)
    (p : Mixta X) (r : Mixta Y) (t : 0<X) (k : Y≤X) (c : X.Coprime Y)
    (e : X*(inicio n a+(2*(saltos n a).sum+2))≤Y*(inicio n a+(2*(saltos n a).sum+2)+1)) :
    ∀ i, X*(inicio n a+1)≤ i → i+plazo (saltos n a)<X*(inicio n a+1+1) →
      F n (i+plazo (saltos n a))=F n i := by
  let U := 2*(saltos n a).sum+2
  have g : U+1≤A := q.2.1
  have b : X*(inicio n a)+X*U≤Y*(inicio n a)+Y*A := by
    rw [←mul_add,←mul_add]
    exact e.trans (Nat.mul_le_mul_left Y (by unfold U at g;omega))
  have db := Nat.mul_le_mul_right (inicio n a) k
  have j : X*(saltos n a).sum+Y*(saltos n a).sum≤X*U := by
    have d := Nat.mul_le_mul_right (saltos n a).sum k
    rw [show X*U=2*(X*(saltos n a).sum)+2*X by unfold U;ring]
    omega
  have o := periodo_local (positivos q.1) t c
    (restringe (ley q u₀ b₀ h x₀ p) le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_left X (by omega : U≤A)) _))
    (restringe (ley q u₀ b₀ h ((Nat.mul_le_mul_right _ k).trans x₀) r) db b) j
  intro i lo hi
  rw [Nat.mul_succ] at lo
  rw [Nat.mul_succ,Nat.mul_succ] at hi
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : X*inicio n a ≤ i)
  have w : X*2≤X*U := Nat.mul_le_mul_left X (by unfold U;omega)
  have y := o z (by omega)
  unfold tras at y
  rwa [add_assoc]


theorem finita (p : 0<m) (n : ℕ) :
    ∃ s>0, ∃ r>0, ∀ H, ∃ k≥H, ∃ B, ∀ F, Hasta n m B F →
    ∀ i, Ventana r k i → Ventana r k (i+s) → F n (i+s)=F n i := by
  obtain ⟨A,a,q⟩ := prepara p n
  obtain ⟨R,b⟩ := denominador a n
  refine ⟨plazo (saltos n a),positivo (positivos q.1),inicio n a+1,by omega,fun H=>?_⟩
  obtain ⟨k,u,w,g,v⟩ := CodexBLasCuatroEscalasDelPuente.variable_grande
    (by omega : 0 < inicio n a+(2*(saltos n a).sum+2)) H
  have c : (2^k).Coprime (3^w) := ((show Nat.Coprime 2 3 by decide).pow_left k).pow_right w
  refine ⟨k,u,2^k*R,fun F h i j l=>?_⟩
  exact ventana q p b h le_rfl ⟨k,0,by simp⟩ ⟨0,w,by simp⟩ (by positivity) g c v i j.1 l.2

end CodexBAvocetasSoloSeUsanFinitasEscalas
#print axioms CodexBAvocetasSoloSeUsanFinitasEscalas.ley
#print axioms CodexBAvocetasSoloSeUsanFinitasEscalas.ventana
#print axioms CodexBAvocetasSoloSeUsanFinitasEscalas.finita
