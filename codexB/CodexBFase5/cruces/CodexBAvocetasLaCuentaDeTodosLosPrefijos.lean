import CodexBAvocetasUnBloqueProhibidoPorPrefijo

/- Codex B · R1504 · Avocetas. El número de prefijos altos permitidos se acota por una potencia de base estrictamente menor. -/
namespace CodexBAvocetasLaCuentaDeTodosLosPrefijos
open Salidas (T iterar sumar)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)
open CodexBAvocetasInfinitosGanadoresAunSinPlazo (sin_techo)
open CodexBPasoTernario (ajusta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (socio)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa fija unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open CodexBAvocetasUnaSubprogresionEnteraPierde (Huecos rivales huecos)
variable {f₀ g₀ : ℕ → Prop} {R₀ : Finset (ℕ → Prop)}
open CodexBAvocetasHuecosDeUnaFamiliaFinita (hereda compone comun)
open CodexBAvocetasLosRestosDeUnLectorFinito (Finito Puede propio baja hueco)
open CodexBAvocetasUnBloqueProhibidoPorPrefijo (hijos faltan)

open Classical in
noncomputable def prefijos (b : ℕ) (F : ℕ → Prop) (D j : ℕ) :=
  (range (D^j)).filter (Puede b F)

def ramasBase (D x : ℕ) := fun r=>D*x+r

noncomputable def ramas (b : ℕ) (F : ℕ → Prop) (D x : ℕ) :=
  (hijos b F D x).image (ramasBase D x)

theorem cubre (p : 0<D) (l : D=b^m) (j : ℕ) :
    prefijos b f₀ D (j+1)⊆ (prefijos b f₀ D j).biUnion (ramas b f₀ D) := by
  classical
  intro n t
  obtain ⟨a,h⟩ := mem_filter.mp t
  have z := mem_range.mp a
  rw [pow_succ] at z
  have r := Nat.mod_lt n p
  have e : D*(n/D)+n%D=n := by rw [add_comm,Nat.mod_add_div]
  have v : Puede b f₀ (D*(n/D)+n%D) := by rwa [e]
  have g : Puede b f₀ (n/D) := by
    have q : Puede b f₀ (b^m*(n/D)+n%D) := by rwa [←l]
    exact baja (by rw [←l];exact r) q
  exact mem_biUnion.mpr ⟨n/D,mem_filter.mpr
    ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr z),g⟩,
    mem_image.mpr ⟨n%D,mem_filter.mpr ⟨mem_range.mpr r,v⟩,e⟩⟩

theorem cuenta (p : 0<A) (u : A+B<D) (a : ∀n,¬Puede b f₀ (A*n+B))
    (l : D=b^m) (j : ℕ) : (prefijos b f₀ D j).card≤(D-1)^j := by
  classical
  induction j with
  | zero => exact (card_filter_le ..).trans (by rw [card_range,pow_zero,pow_zero])
  | succ j ih =>
    have r (x : ℕ) (_ : x∈prefijos b f₀ D j) :
        (ramas b f₀ D x).card≤D-1 := card_image_le.trans (faltan p u a x)
    rw [pow_succ]
    exact (card_le_card (cubre (by omega : 0<D) l j)).trans
      ((card_biUnion_le_card_mul _ _ _ r).trans (Nat.mul_le_mul_right _ ih))

end CodexBAvocetasLaCuentaDeTodosLosPrefijos
#print axioms CodexBAvocetasLaCuentaDeTodosLosPrefijos.cubre
#print axioms CodexBAvocetasLaCuentaDeTodosLosPrefijos.cuenta
