import CodexBAvocetasDoceMasLaMitad

/- Codex B · R1016 · Avocetas. Al menos tres impares impiden terminar en par en el destino superior incluso cuando se dispone de cinco ceros. -/
namespace CodexBAvocetasLaQuintaDivision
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

theorem veintisiete (v : 3≤w) : 3^w%27=0 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [pow_add,show 3^3=27 by decide]
  omega

theorem atras (f : Firma d i w y) (v : 3≤w) (a : y%3=1 ∨ y%9=5) :
    ∃ j x, Firma (d-1) j w x ∧ x%27=(2*y)%27 := by
  cases d with
  | zero => have := ancho f;omega
  | succ d =>
    obtain ⟨j,u,x,b,l,p,r,t,_⟩ := baja f
    interval_cases b
    · have e := veintisiete (w:=u) (by omega)
      rw [par] at p
      have g : u=w := by omega
      exact ⟨j,x,g ▸ l,by omega⟩
    have q := unidad l (by omega)
    have m := tres (w:=u) (by omega)
    rw [non] at p
    omega

theorem once (v : 3≤w) (g : d≤w+1) (f : Firma d i w x) (h : x%27=11) :
    False := by
  have b := ancho f
  rcases Nat.eq_or_lt_of_le b with rfl|q
  · have m := veintisiete v
    have u := fin w
    have l := completa f
    omega
  rw [show d=w+1 by omega] at f
  obtain ⟨j,u,y,t,l,p,r,a,_⟩ := baja f
  interval_cases t
  · have e : u=w := by omega
    subst u
    have m := veintisiete v
    have s := fin w
    have z := completa l
    rw [par] at p
    omega
  have m := nueve (w:=u) (by omega)
  rw [non] at p
  have e : y%9=7 := by omega
  obtain ⟨k,z,n,eq⟩ := termina l (by omega) (.inl (by omega))
  rw [show w-1=u by omega] at n
  have s := fin u
  have b' := completa n
  omega

theorem cinco (v : 3≤w) (g : d≤w+4) (f : Firma d i w x) (p : Paso w x 0 (U w)) :
    False := by
  have a := fin w
  have b := veintisiete v
  rw [par] at p
  have l : x%27=25 := by omega
  obtain ⟨j,r,u,t⟩ := atras f v (.inl (by omega))
  have e : r%27=23 := by omega
  obtain ⟨k,s,q,o⟩ := atras u v (.inr (by omega))
  have c : s%27=19 := by omega
  obtain ⟨m,z,h,n⟩ := atras q v (.inl (by omega))
  exact once v (by omega) h (by omega)

end CodexBAvocetasLaQuintaDivision
#print axioms CodexBAvocetasLaQuintaDivision.veintisiete
#print axioms CodexBAvocetasLaQuintaDivision.atras
#print axioms CodexBAvocetasLaQuintaDivision.once
#print axioms CodexBAvocetasLaQuintaDivision.cinco
