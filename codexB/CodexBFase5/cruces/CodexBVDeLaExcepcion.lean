import CodexBSoloDosRelevos

/- Codex B · La clase excepcional y la V que la abarca. En el
   mapa clásico, el vértice es 16*Z. En el atajo es 8*Z. -/
namespace CodexBVDeLaExcepcion
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBArranque (P)
open CodexBDosRelevos
open CodexBPuestoLigero (ligero puesto paso)
open CodexBRutasDeRelevo (excepcion)
open CodexBSoloDosRelevos (exacta)
open CodexBUltimoBrazo (V)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {n z : ℕ} {R : ℕ → Prop}

theorem residuo (n : ℕ) : Z n%3=1 := by rw [Z];omega

theorem faltan (n : ℕ) : ¬puesto 28 (Z n) := by
  rintro ⟨w,⟨p,u⟩,i,l,e⟩
  rcases (exacta p l).mp e with ⟨_,rfl⟩|⟨_,rfl⟩
  · rw [pesoX] at u;omega
  rw [pesoY] at u;omega

theorem pared (l : z%3≠0) : ¬puesto 28 z ↔ excepcion z := by
  constructor
  · exact fun h=>(CodexBFaltaUnaClase.alcance l).resolve_left h
  intro h
  rw [es h]
  exact faltan _

theorem necesita (h : cubre R) (n : ℕ) : R (X n) ∨ R (Y n) := by
  obtain ⟨w,p,b,i,l,e⟩ := h (Z n) (by rw [residuo];decide)
  rcases (exacta p l).mp e with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact Or.inl b
  exact Or.inr b

theorem seleccion (u : ∀ w, ligero w → R w) :
    cubre R ↔ ∀ n, R (X n) ∨ R (Y n) := ⟨necesita,basta u⟩

theorem un_paso (h : z%3≠0) : puesto 29 z := by
  rcases CodexBFaltaUnaClase.alcance h with a|a
  · exact CodexBPuestoLigero.amplia a
  have f : z%3=1 := by rw [es a,residuo]
  have g : puesto 28 (2*z) := by
    rcases CodexBFaltaUnaClase.alcance (by omega : (2*z)%3≠0) with v|v
    · exact v
    have e : (2*z)%3=1 := by rw [es v,residuo]
    omega
  exact CodexBPuestoLigero.par g

theorem izquierda_impar (n : ℕ) : iterar 28 (X n)=466015408885+1506290861232*n := by
  have e := (alzar 28 (X 0) (34992*n)).1
  rw [show peso 28 (X 0)=16 by decide +kernel,
    show iterar 28 (X 0)=466015408885 by decide +kernel] at e
  rw [show X n=X 0+2^28*(34992*n) by unfold X P;ring,e]
  ring

theorem derecha_par (n : ℕ) : iterar 38 (Y n)=32*Z n := by
  have e := (alzar 38 (Y 0) (23328*n)).1
  rw [show peso 38 (Y 0)=18 by decide +kernel,
    show iterar 38 (Y 0)=2796092453312 by decide +kernel] at e
  rw [show Y n=Y 0+2^38*(23328*n) by unfold Y P;ring,e,Z]
  ring

theorem uve (n : ℕ) :
    iterar 28 (X n)%2=1 ∧ V (iterar 28 (X n))=16*Z n ∧
    iterar 38 (Y n)=32*Z n ∧ iterar 39 (Y n)=16*Z n := by
  have b : iterar 39 (Y n)=16*Z n := by
    rw [show 39=38+1 by rfl,sumar,derecha_par,iterar,iterar,T,ite_eq_left (by omega)]
    omega
  rw [izquierda_impar,V]
  exact ⟨by omega,by rw [Z];ring,derecha_par n,b⟩

theorem reunion (n : ℕ) :
    iterar 29 (X n)=8*Z n ∧ iterar 40 (Y n)=8*Z n := by
  obtain ⟨p,u,_,v⟩ := uve n
  have paso (w : ℕ) : iterar 1 w=T w := by rw [iterar,iterar]
  rw [V] at u
  rw [show 29=28+1 by rfl,show 40=39+1 by rfl,sumar,sumar,v,paso,paso,
    T,ite_eq_right (by omega),u,T,ite_eq_left (by omega)]
  omega

end CodexBVDeLaExcepcion
#print axioms CodexBVDeLaExcepcion.pared
#print axioms CodexBVDeLaExcepcion.seleccion
#print axioms CodexBVDeLaExcepcion.un_paso
#print axioms CodexBVDeLaExcepcion.uve
#print axioms CodexBVDeLaExcepcion.reunion
