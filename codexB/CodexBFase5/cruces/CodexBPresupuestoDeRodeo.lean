import CodexBPreimagenesConRelevo

/- Codex B · Dos cotas para los caminos en la ventana de 44.
   La longitud se mide en pasos de T, no en enlaces entre viajeros. -/
namespace CodexBPresupuestoDeRodeo
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBPreimagenesConRelevo (llega)
open CodexBVentanaPorCortes (visto contiene)
open CodexBRedPorPrimerCorte (sigue separa)
open CodexBEncuentroDieciseis (viajero)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z i j n m a b : ℕ}

def Via (x y n m : ℕ) :=
  ∃ d≤n, sigue (visto 44) x d ∧ iterar d x=y ∧ peso d x≤m

theorem Via.llega44 (p : Via x y n m) : llega x y := by
  obtain ⟨d,_,h,g,_⟩ := p
  exact ⟨d,h,g⟩

theorem Via.amplia (p : Via x y n m) (l : n≤a) (v : m≤b) : Via x y a b := by
  obtain ⟨d,t,h,g,k⟩ := p
  exact ⟨d,t.trans l,h,g,k.trans v⟩

theorem Via.une (p : Via x y n m) (q : Via y z a b) : Via x z (n+a) (m+b) := by
  obtain ⟨d,t,h,rfl,k⟩ := p
  obtain ⟨e,u,r,g,l⟩ := q
  exact ⟨d+e,Nat.add_le_add t u,(separa _ _ _ _).mpr ⟨h,r⟩,
    by rwa [sumar],by rw [Cota.sumaPeso];exact Nat.add_le_add k l⟩

theorem quieto (x n m : ℕ) : Via x x n m :=
  ⟨0,Nat.zero_le _,fun _ h=>by omega,by rw [iterar],by rw [peso];omega⟩

theorem uno (p : visto 44 x) (h : x%2≤m) : Via x (T x) 1 m := by
  refine ⟨1,le_rfl,fun i l=>?_,by rw [iterar,iterar],by rw [peso,peso,add_zero];exact h⟩
  rw [show i=0 by omega,iterar]
  exact p

theorem abre (p : viajero x) (l : i≤44) : Via x (iterar i x) i (peso i x) :=
  ⟨i,le_rfl,contiene p l,rfl,le_rfl⟩

theorem Via.cota (p : Via x y n m) : x≤2^n*y := by
  obtain ⟨d,l,_,rfl,_⟩ := p
  exact (CodexBSinRadioDeEncuentro.acota d x).1.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))

end CodexBPresupuestoDeRodeo
#print axioms CodexBPresupuestoDeRodeo.Via.llega44
#print axioms CodexBPresupuestoDeRodeo.Via.une
#print axioms CodexBPresupuestoDeRodeo.Via.cota
