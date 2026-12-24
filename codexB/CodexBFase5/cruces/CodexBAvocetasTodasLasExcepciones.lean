import CodexBAvocetasDosBordes

/- Codex B · R681 · Avocetas. Toda excepción de la ventana final se copia en una columna válida a cada segundo nivel. En los niveles intermedios no hay ninguna reunión en esa ventana. -/
namespace CodexBAvocetasTodasLasExcepciones
open Salidas (iterar)
open CodexBAvocetasFilaDeUves
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasDosBordes
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def traslado (d i r : ℕ) := i+2^(d+r)-2^d

variable {d i j k : ℕ}

theorem refleja (t : i<2^d) : Espejo d i (2^d-1-i) := by
  unfold Espejo
  omega

theorem conserva (f : Espejo d i j) (r : ℕ) : Espejo (d+r) (traslado d i r) j := by
  have b : 2^d≤2^(d+r) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold traslado Espejo at *
  omega

theorem valida (t : i<2^d) (r : ℕ) : traslado d i r<2^(d+r) := by
  have g := conserva (refleja t) r
  unfold Espejo at g
  omega

theorem heredada (t : i<2^d) (g : Adicional d i k) (r : ℕ) :
    k=0 ∧ iterar (d+r+1) (V (traslado d i r))≠1 ∧
    ∀ m, (Ventana (d+r) (traslado d i r) m ↔ m=0 ∧ r%2=0) ∧
      (Adicional (d+r) (traslado d i r) m ↔ m=0 ∧ r%2=0) := by
  have f := refleja t
  have v := conserva f r
  obtain ⟨l,h,b⟩ := (adicional f _).mp g
  have a := sigue h r
  rw [show d+1+r=d+r+1 by omega] at a
  have n := excluyentes v a.1
  refine ⟨l,n,fun m=>?_⟩
  rw [explicacion v,adicional v,reloj,Derecha,a.2,a.1]
  omega

theorem cada_dos (t : i<2^d) (g : Adicional d i k) (n : ℕ) :
    Adicional (d+2*n) (traslado d i (2*n)) k ∧
    ¬Ventana (d+(2*n+1)) (traslado d i (2*n+1)) k := by
  have h := (heredada t g (2*n)).1
  rw [((heredada t g (2*n)).2.2 k).2,((heredada t g (2*n+1)).2.2 k).1]
  omega

theorem testigo : Adicional 5 28 0 := by
  rw [adicional (j:=3) (by unfold Espejo;decide)]
  unfold Derecha
  decide +kernel

theorem infinita (n : ℕ) :
    Adicional (5+2*n) (2^(5+2*n)-4) 0 ∧
    ¬Ventana (6+2*n) (2^(6+2*n)-4) 0 := by
  have a := cada_dos (by decide : 28<2^5) testigo n
  unfold traslado at a
  rw [show 5+(2*n+1)=6+2*n by omega] at a
  rw [show 28+2^(5+2*n)-2^5=2^(5+2*n)-4 by omega,
    show 28+2^(6+2*n)-2^5=2^(6+2*n)-4 by omega] at a
  exact a

end CodexBAvocetasTodasLasExcepciones
#print axioms CodexBAvocetasTodasLasExcepciones.refleja
#print axioms CodexBAvocetasTodasLasExcepciones.conserva
#print axioms CodexBAvocetasTodasLasExcepciones.valida
#print axioms CodexBAvocetasTodasLasExcepciones.heredada
#print axioms CodexBAvocetasTodasLasExcepciones.cada_dos
#print axioms CodexBAvocetasTodasLasExcepciones.testigo
#print axioms CodexBAvocetasTodasLasExcepciones.infinita
