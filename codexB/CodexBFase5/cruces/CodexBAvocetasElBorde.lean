import CodexBAvocetasRelojesLibres
import CodexBUnImparNoBasta

/- Codex B · R669 · Avocetas. El adelanto excepcional del reloj libre sólo puede ocurrir en la segunda visita de una potencia de dos. -/
namespace CodexBAvocetasElBorde
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBAvocetasUltimos (rama corta)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasDosParejas (Reunion salida)
open CodexBAvocetasCopias (puntas conserva)
open CodexBAvocetasAntesDeLaVuelta (antes)
open CodexBAvocetasLaParejaQueFalla (fuera)
open CodexBUnImparNoBasta (pares)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Borde (x d k : ℕ) := k=0 ∧ ∃ j, x=2^j ∧ d=j+2

variable {x d k j : ℕ}

theorem trece (a : 0<x) (l : iterar d x=1) (u : j<d)
    (e : iterar j (rama x d (3*3^k))=13) : Borde x d k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u.le
  rw [corta,show 2^t*3^peso j x*(3*3^k)=3*(2^t*3^(peso j x+k)) by rw [pow_add];ring] at e
  have v := positivo a j
  have w : 2^t ≤ 2^t*3^(peso j x+k) := Nat.le_mul_of_pos_right _ (by positivity)
  have s : t≤2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  have b : t=2 := by
    by_contra! g
    have r : t=1 := by omega
    rw [r,sumar] at l
    simp only [iterar,T] at l
    rw [r] at e
    split at l <;> omega
  rw [b] at e
  have f : 3^(peso j x+k)≤3^0 := by omega
  have n := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp f
  rw [show peso j x+k=0 by omega] at e
  exact ⟨by omega,j,by rw [pares (show peso j x=0 by omega),show iterar j x=1 by omega,mul_one],
    by omega⟩

theorem unica (a : 0<x) (l : iterar d x=1) (h : peso d x+k=1)
    (r : Reunion x d k) : Borde x d k := by
  have t (p : ℕ) : iterar d (rama x d (p*3^k))=1+p*3 := by rw [salida,l,h,pow_one]
  have f : iterar 4 (1+3*3)=2 := by decide +kernel
  have g : iterar 4 (1+2*3)=13 := by decide +kernel
  rw [Reunion,puntas,sumar,sumar,t,t] at r
  rcases r with ⟨i,b,e⟩|⟨i,b,e⟩
  · rcases lt_or_ge i d with u|u
    · have w := antes a u l (2*3^k)
      rw [e,f,show 4*3^peso d x*(2*3^k)=8*3^(peso d x+k) by rw [pow_add];ring,h] at w
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar,t] at e
    exact False.elim (fuera 0 ⟨j,by omega,4,le_rfl,e⟩)
  rcases lt_or_ge i d with u|u
  · exact trece a l u (e.trans g)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [sumar,t] at e
  exact False.elim (fuera 0 ⟨4,le_rfl,j,by omega,e.symm⟩)

theorem si (h : Borde x d k) : Reunion x d k := by
  obtain ⟨rfl,j,rfl,rfl⟩ := h
  have r (p : ℕ) : rama (2^j) (j+2) p=2^j*rama 1 2 p := by
    unfold rama
    rw [pow_add]
    ring
  rw [Reunion,r,r,add_assoc]
  apply conserva
  exact ⟨6,le_rfl,0,by decide,by decide +kernel⟩

end CodexBAvocetasElBorde
#print axioms CodexBAvocetasElBorde.trece
#print axioms CodexBAvocetasElBorde.unica
#print axioms CodexBAvocetasElBorde.si
