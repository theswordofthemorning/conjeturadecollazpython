import CodexBCubreReloj

/- Codex B · Dos impares en posiciones i,j dan la corrección
   3·2^i+2^j. Con j-i fijo, variar i recorre un arco de unidades
   ordenadas por multiplicación por dos. -/
namespace CodexBDosPosiciones
open Salidas Reinicios CodexBTrazo CodexBCorreccion CodexBResiduoTrazo
open CodexBVentanaTernaria CodexBCubreReloj CodexBRelojMixto
variable {x y d k r c w i j z a J K n : ℕ}

theorem uno : Forma d 1 c ↔ ∃ i<d, c=2^i := by
  constructor
  · intro h
    cases h with
    | @agrega _ i _ _ l p =>
      cases p
      exact ⟨i,l,by simp⟩
  rintro ⟨i,l,rfl⟩
  simpa using Forma.agrega l (.vacia i)

theorem dos : Forma d 2 c ↔ ∃ j<d, ∃ i<j, c=3*2^i+2^j := by
  constructor
  · intro h
    cases h with
    | @agrega _ j _ _ l p =>
      obtain ⟨i,t,rfl⟩ := uno.mp p
      exact ⟨j,l,i,t,rfl⟩
  rintro ⟨j,l,i,t,rfl⟩
  exact .agrega l (uno.mpr ⟨i,t,rfl⟩)

def Acierta (k d a : ℕ) := ∃ j<d, ∃ i<j, 3*2^i+2^j ≡ a [MOD 3^(k+2)]

theorem exacta (k d : ℕ) :
    Cubre k d 2 ↔ ∀ a<largo (k+1), Acierta k d (2^a) := by
  constructor
  · intro g a _
    obtain ⟨c,h,f⟩ := g (2^a) (by simpa using CodexBPasoTernario.unidad 1 (by decide) a)
    obtain ⟨j,l,i,t,rfl⟩ := dos.mp h
    rw [add_comm 2 k] at f
    exact ⟨j,l,i,t,f⟩
  intro h a p
  obtain ⟨i,l,f⟩ := potencia p (k+1)
  obtain ⟨j,t,s,u,b⟩ := h i l
  rw [add_comm 2 k]
  exact ⟨_,dos.mpr ⟨_,t,_,u,rfl⟩,b.trans f⟩

theorem arco (t : i<j) (m : j+n<d) (h : 3*2^i+2^j ≡ 2^a [MOD 3^(k+2)]) :
    Acierta k d (2^(a+n)) := by
  refine ⟨j+n,m,i+n,by omega,?_⟩
  simpa only [pow_add,mul_assoc,add_mul] using h.mul_right (2^n)

theorem omite (p : a%3≠0) (h : ¬Acierta k d a) : ¬Cubre k d 2 := by
  intro g
  obtain ⟨c,e,t⟩ := g a p
  obtain ⟨j,v,i,l,rfl⟩ := dos.mp e
  rw [add_comm 2 k] at t
  exact h ⟨j,v,i,l,t⟩

end CodexBDosPosiciones

#print axioms CodexBDosPosiciones.dos
#print axioms CodexBDosPosiciones.exacta
#print axioms CodexBDosPosiciones.arco
#print axioms CodexBDosPosiciones.omite

