/- Cotas globales para los tres residuos posibles en s+4. -/
import TablaCuarto
import ConstanteCuarto
namespace UmbralCuarto
open Salidas RachaDerecha EntradaDirecta DosTrasRacha BaseSalida
open CuartoRacha MetasCuarto TablaCuarto ArbolSalida

theorem acotar {k s v q n A c b l : Nat} (g : 0<k) (a : Sitio k A)
    (h : 81*k+21=2^s*v) (p : iterar n A=c*(q*(3^s*v))+b)
    (t : buscar 1 0 0 l (raiz s q c b)=[]) : l<n := by
  have w : Vale k (iterar n A) (raiz s q c b) := by
    unfold Vale raiz
    dsimp
    rw [p,Nat.mul_add (2^s),Nat.mul_comm (2^s) b,← Nat.add_assoc,Nat.mul_assoc _ 81 k,
      ← Nat.mul_add,h,Nat.mul_left_comm _ (2^s)]
    simp only [Nat.mul_assoc]
  have z : Sitio (1*k+0) A := by simpa using a
  apply Nat.lt_of_not_le
  intro d
  obtain ⟨r,m,_⟩ := cubre (by omega) z l 0 n (raiz s q c b)
    (by exact Nat.pow_pos (by decide)) d w
  rw [t] at m
  contradiction

theorem otra {k n A : Nat} (g : 0<k) (a : Sitio k A)
    (p : iterar n A=54*k+14) : 10≤n := by
  have z : Sitio (1*k+0) A := by simpa using a
  apply Nat.le_of_not_lt
  intro d
  obtain ⟨r,m,_⟩ := cubre (by omega) z 9 0 n ⟨54,14,1,0⟩
    (by decide) (by omega) (by simp [Vale,p])
  rw [TablaCuarto.otra] at m
  contradiction

theorem casos {k s F G A j q : Nat} (g : 0<k) (e : Rama k s F)
    (t : q=1 ∨ q=3) (u : G=q*F) (b : Escala F G) (p : Entrada k A s j) :
    2*s+3≤j ∧
    ((G%16=1 ∧ s=0 ∧ k%16=12 ∧ 5≤j) ∨
     (G%16=9 ∧ pisoNueve s q≤j) ∨
     (G%16=13 ∧ max 25 (s+23)≤j)) := by
  have a := p.1
  have l := necesarias e b p
  have f : G=81*k+21 → s=0 := by
    intro r
    exact (cero e b (by omega)).1
  obtain ⟨v,h,_,rfl⟩ := e
  have w : q∈[1,3] := by simp; omega
  have c {n C B : Nat} (y : 0<B) (z : B≤2*C) (r : iterar n A=C*G+B) : 2*s≤n+1 := by
    rw [u,← Nat.mul_assoc C] at r
    exact ConstanteCuarto.lineal g a h y
      (Nat.le_trans z (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right C (by omega)))) r
  have m : pisoNueve s q≤s+23 := by
    unfold pisoNueve
    repeat' first | omega | split
  rcases l with ⟨y,z,_,_,r,d,rfl,_⟩|⟨y,r⟩|⟨y,d,rfl,r⟩
  · exact ⟨by omega,Or.inl ⟨y,z,r,by omega⟩⟩
  · have goal : 2*s+3≤j ∧ pisoNueve s q≤j := by
      rcases r with ⟨d,rfl,r⟩|⟨d,rfl,r|⟨f1,r⟩⟩
      · have := c (by decide) (by decide) r
        by_cases x : s<20
        · rw [u] at r
          have := acotar g a h r (TablaCuarto.tres s (List.mem_range.mpr x) q w)
          omega
        omega
      · have := c (by decide) (by decide) r
        by_cases x : s<20
        · rw [u] at r
          have := acotar g a h r (TablaCuarto.dos s (List.mem_range.mpr x) q w)
          omega
        omega
      have x := f f1
      have i := otra g a r
      have : q=1 := by
        subst s
        rw [Nat.pow_zero,Nat.one_mul] at h u
        rcases t with rfl|rfl <;> omega
      subst q
      subst s
      exact ⟨by omega,by change 13≤d+5; omega⟩
    exact ⟨goal.1,Or.inr (Or.inl ⟨y,goal.2⟩)⟩
  have := c (by decide) (by decide) r
  refine ⟨by omega,Or.inr (Or.inr ⟨y,?_⟩)⟩
  by_cases x : s<20
  · rw [u] at r
    have := acotar g a h r (TablaCuarto.nueve s (List.mem_range.mpr x) q w)
    omega
  omega

#print axioms acotar
#print axioms otra
#print axioms casos
end UmbralCuarto
