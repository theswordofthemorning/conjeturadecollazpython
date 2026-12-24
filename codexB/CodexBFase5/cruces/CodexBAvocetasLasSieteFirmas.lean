import CodexBAvocetasCuatroParesNoAlcanzan

/- Codex B · R1008 · Avocetas. La lista de las firmas sin representante favorable es exacta. Cada una se alcanza. -/
namespace CodexBAvocetasLasSieteFirmas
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
open CodexBAvocetasQueParidadPermiteLaLlegada (tres nueve unidad extremos termina completa)
open CodexBAvocetasCuatroParesNoAlcanzan (cuatro ultimo anteultimo nunca)

theorem bajo (f : Firma d i 1 x) (p : Paso 1 x 0 (U 1)) : x=V 1 := by
  have l := limite f
  rw [par,show U 1=2 by decide] at p
  rw [show V 1=1 by decide]
  norm_num at l p
  omega

theorem impide (e : Borde d w y) (h : Buena d w y) : False := by
  induction d generalizing w y with
  | zero => have := extremos h;omega
  | succ d ih =>
    obtain ⟨u,x,b,p,rfl,t,g⟩ := rompe h
    obtain ⟨v,k,c,⟨a,rfl⟩|⟨a,rfl⟩⟩ := e
    · have z : Buena d u x := g.resolve_right (by omega)
      have f := z.choose_spec.1
      interval_cases b
      · by_cases l : u=1
        · subst u
          have q := extremos z
          exact ih ⟨le_rfl,k-1,.inl rfl,.inr ⟨by omega,bajo f p⟩⟩ z
        exact cuatro (by omega) (by omega) f p
      have q := extremos z
      exact ih ⟨q.1,k,by omega,.inl ⟨by omega,ultimo f p⟩⟩ z
    interval_cases b
    · have z : Buena d u x := g.resolve_right (by omega)
      have f := z.choose_spec.1
      exact ih ⟨by omega,k,by omega,.inl ⟨by omega,anteultimo f p⟩⟩ z
    exact nunca p

theorem exacto (h : Firma d i w y) (v : 1≤w) : ¬Buena d w y ↔ Borde d w y := by
  refine ⟨fun g=>?_,impide⟩
  exact ((clasifica h).resolve_left (by omega)).resolve_right g

theorem ceros (d : ℕ) : Firma d 0 0 0 := by
  induction d with
  | zero => exact vacia
  | succ d ih =>
    constructor
    · positivity
    · rw [peso,show T 0=0 by exact Salidas.paso _ (.inl rfl),ih.cuenta]
    rw [iterar,show T 0=0 by exact Salidas.paso _ (.inl rfl),ih.valor]

theorem existe (k w : ℕ) : ∃ i, Firma (w+2*k) i w (U w) := by
  induction w with
  | zero => rw [zero_add]; exact ⟨0,ceros _⟩
  | succ w ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,_,t⟩ := sube h (extiende w)
    rw [show w+1+2*k=w+2*k+1 by omega]
    exact ⟨_,t⟩

theorem ocurre (e : Borde d w y) : ∃ i, Firma d i w y := by
  obtain ⟨_,k,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact existe k w
  obtain ⟨i,h⟩ := existe k w
  obtain ⟨j,_,t⟩ := sube h (divide w)
  exact ⟨_,t⟩

end CodexBAvocetasLasSieteFirmas
#print axioms CodexBAvocetasLasSieteFirmas.bajo
#print axioms CodexBAvocetasLasSieteFirmas.impide
#print axioms CodexBAvocetasLasSieteFirmas.exacto
#print axioms CodexBAvocetasLasSieteFirmas.ceros
#print axioms CodexBAvocetasLasSieteFirmas.existe
#print axioms CodexBAvocetasLasSieteFirmas.ocurre
