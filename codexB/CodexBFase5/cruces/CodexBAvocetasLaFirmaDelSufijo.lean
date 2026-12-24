import CodexBAvocetasMenosColumnasConErrores

/- Codex B · R1001 · Avocetas. Al añadir un paso, el bit elegido y la firma anterior fijan la nueva firma. El representante puede cambiar por una potencia de dos. -/
namespace CodexBAvocetasLaFirmaDelSufijo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}

structure Firma (d i w y : ℕ) : Prop where
  bajo : i < 2^d
  cuenta : peso d i=w
  valor : iterar d i=y

def Paso (w y b z : ℕ) : Prop :=
  ∃ j≤1, (y+3^w*j)%2=b ∧ T (y+3^w*j)=z

theorem limite (h : Firma d i w y) : y<3^w := by
  have u := suelo d i
  rwa [Nat.div_eq_of_lt h.bajo,zero_add,mul_one,h.cuenta,h.valor] at u

theorem ancho (h : Firma d i w y) : w≤d := h.cuenta ▸ pocos d i

theorem impar (w : ℕ) : 3^w%2=1 := by
  induction w with
  | zero => decide
  | succ w ih => rw [pow_succ];omega

theorem partes (d i : ℕ) : peso (d+1) i=peso d i+iterar d i%2 := by
  induction d generalizing i with
  | zero => simp [peso,iterar]
  | succ d ih => rw [peso,ih,peso,Salidas.abrir,add_assoc]

theorem elige (w y : ℕ) (t : b≤1) : ∃ z, Paso w y b z := by
  by_cases h : y%2=b
  · exact ⟨T y,0,by omega,by simp [h]⟩
  exact ⟨T (y+3^w),1,by omega,by rw [mul_one];have := impar w;omega,by rw [mul_one]⟩

theorem unica (h : Paso w y b z) (g : Paso w y b t) : z=t := by
  obtain ⟨j,e,p,rfl⟩ := h
  obtain ⟨k,f,q,rfl⟩ := g
  have := impar w
  interval_cases j <;> interval_cases k <;> simp only [mul_zero,mul_one,add_zero] at * <;> first | rfl | omega

theorem sube (h : Firma d i w y) (g : Paso w y b z) :
    ∃ j≤1, Firma (d+1) (i+2^d*j) (w+b) z := by
  obtain ⟨j,l,p,q⟩ := g
  refine ⟨j,l,?_,?_,?_⟩
  · have a := h.bajo
    rw [pow_succ]
    have u : 2^d*j≤2^d := by simpa using Nat.mul_le_mul_left (2^d) l
    omega
  · rw [partes,(alzar ..).1,(alzar ..).2,h.cuenta,h.valor,p]
  · rw [sumar,(alzar ..).1,h.cuenta,h.valor,iterar,iterar]
    exact q

theorem baja (h : Firma (d+1) i w y) :
    ∃ j u x b, Firma d j u x ∧ Paso u x b y ∧ w=u+b ∧
      b≤1 ∧ i=j+2^d*(i/2^d) := by
  let j := i%2^d
  let k := i/2^d
  have a : i=j+2^d*k := (Nat.mod_add_div i (2^d)).symm
  have l : k≤1 := by
    have v := h.bajo
    rw [pow_succ] at v
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm]))
  refine ⟨j,peso d j,iterar d j,iterar d i%2,⟨Nat.mod_lt _ (by positivity),rfl,rfl⟩,
    ⟨k,l,?_,?_⟩,?_,by omega,a⟩
  · rw [←(alzar ..).1,←a]
  · rw [←(alzar ..).1,←a,←h.valor,sumar,iterar,iterar]
  · rw [←h.cuenta,partes,←(alzar d j k).2,←a]

end CodexBAvocetasLaFirmaDelSufijo
#print axioms CodexBAvocetasLaFirmaDelSufijo.limite
#print axioms CodexBAvocetasLaFirmaDelSufijo.ancho
#print axioms CodexBAvocetasLaFirmaDelSufijo.impar
#print axioms CodexBAvocetasLaFirmaDelSufijo.partes
#print axioms CodexBAvocetasLaFirmaDelSufijo.elige
#print axioms CodexBAvocetasLaFirmaDelSufijo.unica
#print axioms CodexBAvocetasLaFirmaDelSufijo.sube
#print axioms CodexBAvocetasLaFirmaDelSufijo.baja
