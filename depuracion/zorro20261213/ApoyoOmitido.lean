/- Cota exacta para un apoyo derecho descartado por la elección
   de códigos. Los caminos usados aquí ya existen a fecha cero. -/
import AnteriorImpar
import BiyeccionRetorno
namespace ApoyoOmitido
open Salidas VecinasPrefijo TerminalesHuella RedHuellas IndiceTerminal
open InduccionImpares AnteriorImpar

variable {l j m s L H v : Nat}

def Perdido (v m L H : Nat) := v/2<L ∧ m<v/2 ∧ ¬Menor v L H ∧
  Red L H (origen v) (81*m+20)

theorem omitido (p : Perdido v m L H) : ¬Clases (9*m+2) := by
  intro u
  have g : Elegido (2*m+1) := by unfold Elegido Clases at *;dsimp;omega
  have a := p.2.1
  have e : origen (2*m+1)=81*m+20 := by unfold origen;split <;> omega
  exact p.2.2.1 ⟨2*m+1,by omega,g,by rw [e];exact p.2.2.2⟩

theorem coste (h : Hoja (81*m+20) s) (q : Indice s j) (p : Perdido v m L H) :
    v≤codigo j := by
  obtain ⟨g,a,b,r⟩ := p
  by_cases w : v≤codigo j
  · exact w
  have e : j=0 ∨ Clases j := by
    by_cases t : s=1
    · have := q.2.2;omega
    have := q.1
    exact Or.inr ((dominio _).mp ⟨s,by omega,q⟩)
  have f : Elegido (codigo j) := (clasificacion _).mpr ⟨j,e,rfl⟩
  have u : Red L H (origen (codigo j)) s := by
    rw [InduccionImpares.valor]
    have t : codigo j/2<L := by omega
    unfold codigo at t
    split at t
    · exact .hoja (l:=j/9) (by omega) (Or.inr (by omega))
        ⟨0,Nat.zero_le _,IndiceTerminal.contiene q⟩
    exact .hoja (l:=j) (by omega) (Or.inl rfl) ⟨0,Nat.zero_le _,IndiceTerminal.contiene q⟩
  exact False.elim (b ⟨_,by omega,f,r.unir ((Red.hoja (by omega : m<L) (Or.inr rfl)
    ⟨0,Nat.zero_le _,h⟩).unir u.vuelta)⟩)

theorem izquierdo (p : Perdido v m L H) (q : Ruta (81*m+20) (6*l+1)) : v≤2*l := by
  obtain ⟨s,h⟩ := hay (a:=6*l+1) (by omega)
  have g := (cota (by omega : 0<6*l+1) (Classical.choose_spec h.1)).1
  obtain ⟨j,t⟩ := IndiceTerminal.existe g h.2
  have e := costo h t
  have b := coste ⟨unir q h.1,h.2⟩ t p
  unfold codigo at b
  split at b <;> omega

theorem cuatro (p : Perdido v m L H) (a : 9*m+2=4*l) : v≤6*l := by
  have b : Baja (81*m+20) (6*(3*l)+1) := Or.inl ⟨by omega,by omega⟩
  exact Nat.le_trans (izquierdo p (uno b)) (by omega)

theorem ocho (p : Perdido v m L H) (a : 9*m+2=8*l+3) : v≤2*(3*l+1) := by
  have b : Baja (81*m+20) (54*l+22) := Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  have c : Baja (54*l+22) (9*(3*l+1)+2) := Or.inl ⟨by omega,by omega⟩
  have e : Baja (9*(3*l+1)+2) (6*(3*l+1)+1) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  exact izquierdo p (unir (uno b) (unir (uno c) (uno e)))

theorem dos (p : Perdido v m L H) (a : 9*m+2=4*l+2) : v≤4*l+2 := by
  have b : Baja (81*m+20) (18*l+10) := Or.inl ⟨by omega,by omega⟩
  have c : Baja (18*l+10) (9*l+5) := Or.inl ⟨by omega,by omega⟩
  have y : Baja (9*l+5) (6*l+3) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  obtain ⟨s,h⟩ := hay (a:=6*l+3) (by omega)
  have g := (cota (by omega : 0<6*l+3) (Classical.choose_spec h.1)).1
  obtain ⟨j,t⟩ := IndiceTerminal.existe g h.2
  have e := AnteriorImpar.menor h.1 (by omega)
  have f := coste ⟨unir (uno b) (unir (uno c) (unir (uno y) h.1)),h.2⟩ t p
  have := t.2.2
  unfold codigo at f
  split at f <;> omega

theorem limite (p : Perdido v m L H) :
    2*v≤27*m+6 ∧ (m%4=0 → v≤9*m+2) ∧ (m%8=1 → 4*v≤27*m+5) ∧
    (4*(v/2)=27*m+6 → v%2=0 ∧ m%4=2) := by
  have e := omitido p
  unfold Clases at e
  by_cases g : m%4=0
  · have := dos (l:=(9*m+2)/4) p (by omega);omega
  by_cases t : m%8=1
  · have := ocho (l:=(9*m+2)/8) p (by omega);omega
  have w : m%4=2 := by
    by_cases b : m%4=2
    · exact b
    exact False.elim (e (by omega))
  have := cuatro (l:=(9*m+2)/4) p (by omega)
  omega

#print axioms omitido
#print axioms coste
#print axioms cuatro
#print axioms ocho
#print axioms dos
#print axioms limite
end ApoyoOmitido
