import CodexBAvocetasElCatalogoDeLasSieteFirmas

/- Codex B · R1006 · Avocetas. El destino tras al menos un impar es unidad. A partir de dos impares, un resto cinco módulo nueve obliga a terminar en par. -/
namespace CodexBAvocetasQueParidadPermiteLaLlegada
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasLosComienzosQueSeReordenan (vuelve solo fila intermedio siguiente seis)
open CodexBAvocetasElCatalogoDeLasSieteFirmas (Borde Lista clasifica)

theorem tres (v : 1≤w) : 3^w%3=0 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
  rw [pow_succ]
  omega

theorem nueve (v : 2≤w) : 3^w%9=0 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [pow_add,show 3^2=9 by decide]
  omega

theorem unidad (f : Firma d i w y) (v : 1≤w) : y%3≠0 := by
  induction d generalizing i w y with
  | zero => have := ancho f;omega
  | succ d ih =>
    obtain ⟨j,u,x,b,l,p,r,t,_⟩ := baja f
    interval_cases b
    · have a := ih l (by omega)
      have q := tres (w:=u) (by omega)
      rw [par] at p
      omega
    rw [non] at p
    omega

theorem extremos (h : Buena d w y) : 1≤w ∧ w<d := by
  induction d generalizing w y with
  | zero =>
    obtain ⟨i,_,a,t,_⟩ := h
    omega
  | succ d ih =>
    obtain ⟨u,x,b,_,_,_,l|e⟩ := rompe h
    · have := ih l;omega
    omega

theorem termina (f : Firma d i w y) (v : 2≤w) (a : y%3=1 ∨ y%9=5) :
    ∃ j x, Firma (d-1) j w x ∧ x%9=(2*y)%9 := by
  cases d with
  | zero => have := ancho f;omega
  | succ d =>
    obtain ⟨j,u,x,b,l,p,r,t,_⟩ := baja f
    interval_cases b
    · have e := nueve (w:=u) (by omega)
      rw [par] at p
      have g : u=w := by omega
      exact ⟨j,x,g ▸ l,by omega⟩
    have q := unidad l (by omega)
    have m := tres (w:=u) (by omega)
    rw [non] at p
    omega

theorem completa (f : Firma w i w y) : y=U w := by
  rcases clasifica f with ⟨h,g⟩|⟨_,k,_,r|s⟩|h
  · subst w;exact g.trans (by decide)
  · exact r.2
  · omega
  have := extremos h
  omega

end CodexBAvocetasQueParidadPermiteLaLlegada
#print axioms CodexBAvocetasQueParidadPermiteLaLlegada.tres
#print axioms CodexBAvocetasQueParidadPermiteLaLlegada.nueve
#print axioms CodexBAvocetasQueParidadPermiteLaLlegada.unidad
#print axioms CodexBAvocetasQueParidadPermiteLaLlegada.extremos
#print axioms CodexBAvocetasQueParidadPermiteLaLlegada.termina
#print axioms CodexBAvocetasQueParidadPermiteLaLlegada.completa
