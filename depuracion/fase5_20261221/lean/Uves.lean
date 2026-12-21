import IgualdadIdentitaria

/- Vicuñas y Ratón. Dos relojes del mapa clásico C sobre los positivos.
   Una V recibe el paso de un impar y de un par. No se corta la órbita en 1. -/
namespace Uves
open IgualdadIdentitaria

def V (v : Nat) : Prop := ∃ k : Nat, v = 6*k+4

def Menor (x : Nat) : Prop := ∃ y, 0 < y ∧ y < x ∧ Identicos x y

def OtraV (v : Nat) : Prop := ∃ u, V u ∧ u < v ∧ Identicos v u

theorem positiva {v : Nat} (h : V v) : 4 ≤ v := by
  obtain ⟨k,rfl⟩ := h
  omega

theorem impar {x : Nat} (hx : x%2=1) : V (3*x+1) :=
  ⟨x/2,by omega⟩

theorem entrada {x : Nat} (hx : x%2=1) : Identicos x (3*x+1) :=
  ⟨1,0,paso_impar hx⟩

theorem de_impar (x : Nat) (h : 0<x) :
    ∃ z, z%2=1 ∧ z≤x ∧ Identicos x z := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases par : x%2=0
    · obtain ⟨z,hz,le,eq⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨z,hz,by omega,identicos_trans ⟨1,0,paso_par par⟩ eq⟩
    exact ⟨x,by omega,Nat.le_refl x,identicos_refl x⟩

/-- El descenso de representantes impares se transporta sin pérdida a las V. -/
theorem menor_iff {x : Nat} (hx : x%2=1) : Menor x ↔ OtraV (3*x+1) := by
  constructor
  · rintro ⟨y,hy,lt,eq⟩
    obtain ⟨z,hz,le,ee⟩ := de_impar y hy
    exact ⟨3*z+1,impar hz,by omega,identicos_trans (identicos_symm (entrada hx))
      (identicos_trans eq (identicos_trans ee (entrada hz)))⟩
  · rintro ⟨u,⟨k,rfl⟩,lt,eq⟩
    have p := entrada (show (2*k+1)%2=1 by omega)
    rw [show 3*(2*k+1)+1=6*k+4 by omega] at p
    exact ⟨2*k+1,by omega,by omega,
      identicos_trans (entrada hx) (identicos_trans eq (identicos_symm p))⟩

theorem descenso : Collatz ↔ ∀ v, V v → 4<v → OtraV v := by
  constructor
  · intro h v hv lt
    have a := (llega_a_1_iff v).mp (h v (by omega))
    exact ⟨4,⟨0,rfl⟩,lt,identicos_trans a (entrada (x:=1) rfl)⟩
  · intro h
    apply ley_implica_collatz
    intro x hx
    by_cases par : x%2=0
    · exact ⟨x/2,by omega,by omega,1,0,paso_par par⟩
    have imp : x%2=1 := by omega
    exact (menor_iff imp).mpr (h _ (impar imp) (by omega))

/-- Subir h veces por la entrada par da h V más, con 2h pasos de regreso. -/
def alta (v h : Nat) := 4^h * v

theorem vuelve (v h : Nat) : camino (2*h) (alta v h) = v := by
  induction h with
  | zero => simp [alta,camino]
  | succ h ih =>
    have a : alta v (h+1) = 4 * alta v h := by
      unfold alta
      rw [Nat.pow_succ',Nat.mul_assoc]
    rw [Nat.mul_succ, Nat.add_comm _ 2, camino_suma, a,
        show camino 2 (4*alta v h)=alta v h by
          rw [camino_mas_uno,camino_mas_uno]
          change paso (paso (4*alta v h))=_
          rw [paso_par (n := 4*alta v h) (by omega),paso_par (by omega)]
          omega, ih]

theorem capas {v : Nat} (hv : V v) (h : Nat) : V (alta v h) ∧ v+h≤alta v h := by
  induction h with
  | zero => simpa [alta] using hv
  | succ h ih =>
    rcases ih with ⟨⟨k,hk⟩,b⟩
    have a : alta v (h+1) = 4 * alta v h := by
      unfold alta
      rw [Nat.pow_succ',Nat.mul_assoc]
    exact ⟨⟨4*k+2,by omega⟩,by omega⟩

theorem misma (v h : Nat) : Identicos (alta v h) v := ⟨2*h,0,vuelve v h⟩

/-- Las dos alturas se eligen por separado. No se acota el encuentro posterior. -/
theorem distancia (v w h k : Nat) :
    Identicos (alta v h) (alta w k) ↔ Identicos v w := by
  constructor
  · exact fun e => identicos_trans (identicos_symm (misma v h))
      (identicos_trans e (misma w k))
  · exact fun e => identicos_trans (misma v h)
      (identicos_trans e (identicos_symm (misma w k)))

/-- El límite de la comparación es la V original, antes de añadir las capas. -/
theorem lejanas : Collatz ↔ ∀ v, V v → 4<v → ∀ h,
    ∃ u, V u ∧ u<v ∧ Identicos (alta v h) u := by
  rw [descenso]
  constructor
  · intro a v hv lo h
    obtain ⟨u,hu,b,e⟩ := a v hv lo
    exact ⟨u,hu,b,identicos_trans (misma v h) e⟩
  · intro a v hv lo
    obtain ⟨u,hu,b,e⟩ := a v hv lo 1
    exact ⟨u,hu,b,identicos_trans (identicos_symm (misma v 1)) e⟩

/-- Incluso una sola clase para todas las V por encima de un corte bastaría. -/
theorem desde_un_corte : Collatz ↔ ∃ M, ∀ v w, V v → V w → M≤v → M≤w →
    Identicos v w := by
  constructor
  · intro h
    refine ⟨1, ?_⟩
    intro v w _ _ a b
    exact identicos_trans ((llega_a_1_iff v).mp (h v a))
      (identicos_symm ((llega_a_1_iff w).mp (h w b)))
  · rintro ⟨M,igual⟩
    apply descenso.mpr
    intro v hv lt
    have h4 : V 4 := ⟨0,rfl⟩
    have a := capas hv M
    have b := capas h4 M
    exact ⟨4,h4,lt,(distancia v 4 M M).mp
      (igual _ _ a.1 b.1 (by omega) (by omega))⟩

end Uves

#print axioms Uves.menor_iff
#print axioms Uves.descenso
#print axioms Uves.vuelve
#print axioms Uves.capas
#print axioms Uves.distancia
#print axioms Uves.lejanas
#print axioms Uves.desde_un_corte
