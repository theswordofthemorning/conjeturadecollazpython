import CodexBAvocetasLibertad
import CodexBDosPrefijosEnCualquierProgresion

/- Codex B · R638 · Avocetas. Basta preguntar una paridad en cada tramo de longitud fija, incluso al restringir los índices a una progresión. -/
namespace CodexBAvocetasFranjas
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasColumnas
open CodexBAvocetasLibertad
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
open CodexBDosPrefijosEnCualquierProgresion (recorta traduce)
open CodexBTodasLasClasesEnCadaLinea (linea)

def lectura (a m : ℕ) (F : Tabla) : Tabla := fun j i => F j (linea a m i)

def FranjaBit (n d L : ℕ) (G : Tabla) (b : Bool) :=
  ∃ j, 0<j ∧ j+L<2^d ∧ ∀ i≤L, lee n G (2^d) (j+i) = b

def Repite (n L : ℕ) (G : Tabla) (b : Bool) :=
  ∀ H, ∃ d≥H, ∀ j, 0<j → j+L<2^d → ∃ i≤L, lee n G (2^d) (j+i) = b

variable {n m a d L j : ℕ} {F G : Tabla} {b : Bool}

theorem coloca (a m n d i : ℕ) (F : Tabla) :
    lee n (lectura a m F) (2^d) i = lee n F (2^d*m) (a+m*i) := by
  apply igual
  intro j _
  unfold lectura
  rw [traduce, mul_assoc]

theorem fija (h : Invariantes F) (v : Distingue (F n)) (p : 0<m) (b : Bool) (L W : ℕ) :
    ∃ w≥W, ∃ y, y%3≠0 ∧ y<3^w ∧ lee n F (3^w*m) y=b ∧
      ∃ H, ∀ d≥H, ∃ t, Franja d w y L t := by
  obtain ⟨k,c⟩ := franjas L
  obtain ⟨w,r,y,s,u,o⟩ := alto h v p b (max k W)
  obtain ⟨H,t⟩ := c w (by omega)
  exact ⟨w,by omega,y,s,u,o,H,fun d a=>t d a y s u⟩

theorem tramos (h : Invariantes F) (v : Distingue (F n)) (p : 0<m) (b : Bool) (a L : ℕ) :
    ∃ H, ∀ d≥H, FranjaBit n d L (lectura a m F) b := by
  obtain ⟨w,_,y,_,_,e,H,t⟩ := fija h v p b (a+m*(L+1)) 0
  refine ⟨H,fun d z=>?_⟩
  obtain ⟨s,_,f,c⟩ := t d z
  obtain ⟨j,o,l,u⟩ := recorta p f
  refine ⟨j,o,l,fun i q=>?_⟩
  obtain ⟨k,g,r⟩ := u i q
  have a := c k g 0
  simp only [mul_zero,zero_add] at a
  rw [coloca,r,columnas h a,e]

theorem incompatible (u : Repite n L G b) (g : ∃ H, ∀ d≥H, FranjaBit n d L G (!b)) :
    False := by
  obtain ⟨H,t⟩ := g
  obtain ⟨d,p,h⟩ := u H
  obtain ⟨k,c,s,e⟩ := t d p
  obtain ⟨i,w,v⟩ := h k c s
  have eq := v.symm.trans (e i w)
  cases b <;> contradiction

theorem constante (h : Invariantes F) (p : 0<m) (u : Repite n L (lectura a m F) b) :
    ∀ x>0, ∀ y>0, F n x=F n y := by
  intro x v y t
  by_contra l
  exact incompatible u (tramos h (n:=n) ⟨x,v,y,t,l⟩ p (!b) a L)

end CodexBAvocetasFranjas
#print axioms CodexBAvocetasFranjas.coloca
#print axioms CodexBAvocetasFranjas.fija
#print axioms CodexBAvocetasFranjas.tramos
#print axioms CodexBAvocetasFranjas.incompatible
#print axioms CodexBAvocetasFranjas.constante
