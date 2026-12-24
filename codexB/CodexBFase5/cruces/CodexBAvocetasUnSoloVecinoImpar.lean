import CodexBAvocetasLaQuintaDivision

/- Codex B · R1017 · Avocetas. El único índice impar que termina en el extremo superior con uno, tres o cinco pares está a quince del borde. Tiene cinco pares y al menos dos impares. -/
namespace CodexBAvocetasUnSoloVecinoImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres nueve unidad extremos termina completa)
open CodexBAvocetasCuatroParesNoAlcanzan (cuatro ultimo anteultimo nunca)
open CodexBAvocetasElBitQueSeAnade (nulo agrega quita alto)
open CodexBAvocetasLasDosOperacionesDelBorde (impar_final par_final)
open CodexBAvocetasLaQuintaDivision (cinco)

theorem divide_todo (z : peso d x=0) : 2^d*iterar d x=x := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih =>
    rw [peso] at z
    have q := ih (x:=T x) (by omega)
    rw [pow_succ',mul_assoc,iterar,q]
    rw [T,ite_eq_left (by omega)]
    omega

theorem uno (h : Firma (1+2*k+1) i 1 (U 1)) (p : i%2=1) : False := by
  have c := h.cuenta
  have a := h.valor
  rw [peso] at c
  rw [iterar] at a
  have q := divide_todo (d:=1+2*k) (x:=T i) (by omega)
  rw [a,show U 1=2 by decide,add_comm 1,pow_succ,CodexBAvocetasUnImparCadaDosPisos.cuadrado,
    T,ite_eq_right (by omega)] at q
  have := CodexBAvocetasCuantasPosicionesTieneCadaParte.uno k
  omega

theorem dos (v : k<3) (h : Firma (2+2*k+1) i 2 (U 2)) (p : i%2=1) :
    k=2 ∧ i+15=2^(2+2*k+1) := by
  have t : ∀ a : Fin 3, ∀ j : Fin 128,
      j.val%2=1 → j.val<2^(2+2*a.val+1) →
      peso (2+2*a.val+1) j.val=2 → iterar (2+2*a.val+1) j.val=U 2 →
        a.val=2 ∧ j.val+15=2^(2+2*a.val+1) := by decide +kernel
  have l : i < 128 := h.bajo.trans_le (show 2^(2+2*k+1)≤2^7 from
    Nat.pow_le_pow_right (by decide) (by omega))
  exact t ⟨k,v⟩ ⟨i,l⟩ p h.bajo h.cuenta h.valor

theorem vecino (v : k<3) (h : Firma (w+2*k+1) i w (U w)) (p : i%2=1) :
    k=2 ∧ i+15=2^(w+2*k+1) := by
  induction w generalizing i with
  | zero => have := nulo h;omega
  | succ w ih =>
    by_cases b : w=0
    · subst w;exact (uno h p).elim
    by_cases t : w=1
    · subst w; exact dos v h p
    rw [show w+1+2*k+1=w+2*k+1+1 by omega] at h ⊢
    obtain ⟨j,l,u,x,f,y,e,r,g⟩ := quita h
    rcases Nat.mod_two_eq_zero_or_one (x+3^u*l) with a|a
    · have m : u=w+1 := by omega
      subst u
      exact (cinco (by omega) (by omega) f ⟨l,y,a,g⟩).elim
    have m : u=w := by omega
    subst u
    obtain ⟨rfl,rfl⟩ := alto f l g a rfl
    rw [mul_one,pow_succ] at e
    obtain ⟨c,z⟩ := ih f (by omega)
    rw [pow_succ 2 (w+2*k+1),pow_succ]
    rw [pow_succ] at z
    omega

end CodexBAvocetasUnSoloVecinoImpar
#print axioms CodexBAvocetasUnSoloVecinoImpar.divide_todo
#print axioms CodexBAvocetasUnSoloVecinoImpar.uno
#print axioms CodexBAvocetasUnSoloVecinoImpar.dos
#print axioms CodexBAvocetasUnSoloVecinoImpar.vecino
