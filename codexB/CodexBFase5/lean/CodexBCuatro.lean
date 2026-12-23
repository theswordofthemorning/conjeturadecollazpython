import CodexBEnlaceFG
import CodexBControles

/- Codex B · El factor cuatro se alcanza en una progresión infinita.
   El socio recorre 55 pasos. La otra dirección se contrasta con 27. -/
namespace CodexBCuatro
open Salidas Reinicios CodexBIdentidad CodexBVisita CodexBFila CodexBPrimerExceso
open CodexBPermanencia CodexBFinito CodexBEnlaceFG

def origen (j : ℕ) := 81+4*3^35*j
def socio (j : ℕ) := 27+2^56*j
def indice (j : ℕ) := 61+3^36*j

theorem caso (j : ℕ) : Admite (origen j) ∧ origen j%4=1 ∧
    origen j%3=0 ∧ 0<socio j ∧ socio j<origen j ∧ Fila (indice j) ∧
    3*origen j+1=4*indice j := by
  unfold Admite Fila origen socio indice
  omega

theorem visita (j : ℕ) :
    iterar 55 (socio j)=T (origen j) ∧ T (origen j)=2*indice j := by
  have k := (alzar 55 27 (2*j)).1
  rw [show iterar 55 27=122 by decide +kernel,show peso 55 27=36 by decide +kernel] at k
  have t : socio j=27+2^55*(2*j) := by unfold socio;ring
  rw [t,k]
  unfold T origen indice
  split <;> omega

theorem primera (j : ℕ) : Primera (origen j) 1 := by
  obtain ⟨_,_,p,g,l,_⟩ := caso j
  refine (exacta (by omega) (i:=0)).mpr ⟨tres p,?_⟩
  exact lt_of_le_of_lt (least (y:=socio j) ⟨55,(visita j).1⟩) l

theorem altura (j : ℕ) : G (indice j)=origen j := by
  obtain ⟨p,r,_,_,_,a,f⟩ := caso j
  obtain ⟨n,k,t⟩ := CodexBFranjas.nacimiento p r
  have y : n=indice j := by omega
  subst n
  exact (aplica a).mpr k

theorem fisica (j : ℕ) : CodexBFila.mayor (4*indice j)=origen j := by
  obtain ⟨p,_,_,_,_,a,_⟩ := caso j
  have r : Fila (4*indice j) := by unfold Fila at *;omega
  refine ((baja r).mpr ⟨p,1,primera j,?_⟩).2.symm
  change clave (T (origen j))=_
  rw [(visita j).2]
  unfold Fila at a
  unfold clave
  split <;> omega

theorem exacta (j : ℕ) : Enlace (indice j) (4*indice j) := by
  have p := (caso j).2.2.2.2.2.1
  exact ⟨p,by unfold Fila at *;omega,(altura j).trans (fisica j).symm⟩

theorem sin_tope (N : ℕ) : ∃ n>N, Enlace n (4*n) :=
  ⟨indice N,by unfold indice;omega,exacta N⟩

theorem veintisiete :
    G 2308=27 ∧ Enlace 2308 46 ∧ 50*46<2308 := by
  have q : Activo 4615 27 := by
    have u : Sale 4615 27 4616 := sale_iff.mpr (by decide +kernel)
    refine ⟨4616,by decide,by decide,u,?_⟩
    intro z _ l g
    have h : ∀ z ∈ Finset.range 27, ¬Sale 4615 z 4616 := by decide +kernel
    exact h _ (Finset.mem_range.mpr l) g
  have r : ¬Activo 4616 27 := by
    rintro ⟨y,_,_,s,_⟩
    have h : salida 4616 27=0 := by decide +kernel
    have t := (sale_iff.mp s).1
    omega
  have e : G 2308=27 := CodexBEscala.coincide rfl q r
  exact ⟨e,⟨rfl,rfl,e.trans CodexBControles.testigo27.2.1.symm⟩,by decide⟩

end CodexBCuatro

#print axioms CodexBCuatro.primera
#print axioms CodexBCuatro.altura
#print axioms CodexBCuatro.fisica
#print axioms CodexBCuatro.exacta
#print axioms CodexBCuatro.sin_tope
#print axioms CodexBCuatro.veintisiete
