import CodexBAvocetasLaFirmaDelSufijo

/- Codex B · R1002 · Avocetas. Una firma admite el comienzo buscado si alguno de sus representantes empieza por unos, cero, uno. Los unos iniciales pueden faltar. -/
namespace CodexBAvocetasElPrimerParAntesDeUnImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)

def Inicio (a i : ℕ) := peso a i=a ∧ iterar a i%4=2
def Favorable (d i : ℕ) := ∃ a, a+2≤d ∧ Inicio a i
def Buena (d w y : ℕ) := ∃ i, Firma d i w y ∧ Favorable d i

theorem alarga (g : a+2≤d) (i k : ℕ) :
    Inicio a (i+2^d*k) ↔ Inicio a i := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [pow_add,pow_add,mul_assoc,mul_assoc]
  unfold Inicio
  rw [(alzar ..).1,(alzar ..).2,show 2^2=4 by decide,mul_left_comm (3^_)]
  omega

theorem inicio (i a : ℕ) :
    iterar a i%4=2 ↔ iterar a i%2=0 ∧ iterar (a+1) i%2=1 := by
  rw [sumar,iterar,iterar]
  unfold T
  split <;> omega

theorem conserva (h : Buena d w y) (p : Paso w y b z) : Buena (d+1) (w+b) z := by
  obtain ⟨i,f,a,t,c⟩ := h
  obtain ⟨k,_,g⟩ := sube f p
  exact ⟨_,g,a,by omega,(alarga t i k).mpr c⟩

theorem rompe (h : Buena (d+1) w y) :
    ∃ u x b, Paso u x b y ∧ w=u+b ∧ b≤1 ∧
      (Buena d u x ∨ (d=u+1 ∧ b=1)) := by
  obtain ⟨i,f,a,t,c⟩ := h
  obtain ⟨j,u,x,b,l,p,r,tb,e⟩ := baja f
  refine ⟨u,x,b,p,r,tb,?_⟩
  by_cases v : a+2≤d
  · left
    rw [e,alarga v] at c
    exact ⟨j,l,a,v,c⟩
  right
  obtain ⟨m,g⟩ := c
  obtain ⟨n,k⟩ := (inicio i a).mp g
  have q : peso d i=u := by rw [e,(alzar ..).2,l.cuenta]
  have z := f.cuenta
  rw [partes,q] at z
  have l' : d=a+1 := by omega
  rw [l',partes,m] at q
  rw [l'] at z
  omega

theorem todos (f : Firma d i d y) (p : Paso d y 0 x) (q : Paso d x 1 z) :
    Buena (d+2) (d+1) z := by
  obtain ⟨j,_,g⟩ := sube f p
  obtain ⟨k,_,h⟩ := sube g q
  let r := i+2^d*j+2^(d+1)*k
  have m : peso d r=d := by
    unfold r
    rw [pow_succ,add_assoc,mul_assoc,←mul_add,(alzar ..).2,f.cuenta]
  have n : peso (d+1) r=d := by unfold r;rw [(alzar ..).2,g.cuenta,add_zero]
  have b : peso (d+1+1) r=d+1 := h.cuenta
  refine ⟨r,h,d,le_rfl,m,(inicio r d).mpr ?_⟩
  rw [partes,n] at b
  rw [partes,m] at n
  omega

end CodexBAvocetasElPrimerParAntesDeUnImpar
#print axioms CodexBAvocetasElPrimerParAntesDeUnImpar.alarga
#print axioms CodexBAvocetasElPrimerParAntesDeUnImpar.inicio
#print axioms CodexBAvocetasElPrimerParAntesDeUnImpar.conserva
#print axioms CodexBAvocetasElPrimerParAntesDeUnImpar.rompe
#print axioms CodexBAvocetasElPrimerParAntesDeUnImpar.todos
