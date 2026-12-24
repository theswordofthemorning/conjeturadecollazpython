import CodexBAvocetasLosRestosDeUnLectorFinito

/- Codex B · R1503 · Avocetas. Una progresión ausente de todos los prefijos descarta por lo menos una prolongación en cada bloque de longitud fija. -/
namespace CodexBAvocetasUnBloqueProhibidoPorPrefijo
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

theorem dentro (p : 0<A) (u : A+B<D) (x : ℕ) : ∃r<D,∃j,D*x+r=A*j+B := by
  let y := D*x
  have l := Nat.mod_lt y p
  have e := Nat.mod_add_div y A
  refine ⟨A-y%A+B,by omega,y/A+1,?_⟩
  change y+(A-y%A+B)=A*(y/A+1)+B
  rw [mul_add,mul_one]
  omega

open Classical in
noncomputable def hijos (b : ℕ) (F : ℕ → Prop) (D x : ℕ) :=
  (range D).filter fun r=>Puede b F (D*x+r)

theorem faltan (p : 0<A) (u : A+B<D) (a : ∀n,¬Puede b f₀ (A*n+B)) (x : ℕ) :
    (hijos b f₀ D x).card≤D-1 := by
  classical
  obtain ⟨r,l,j,e⟩ := dentro p u x
  have t : hijos b f₀ D x⊆(range D).erase r := by
    intro i h
    obtain ⟨g,v⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨fun h=>a j (by rwa [h,e] at v),g⟩
  have q := card_le_card t
  have f := card_erase_add_one (mem_range.mpr l)
  rw [card_range] at f
  omega

end CodexBAvocetasUnBloqueProhibidoPorPrefijo
#print axioms CodexBAvocetasUnBloqueProhibidoPorPrefijo.dentro
#print axioms CodexBAvocetasUnBloqueProhibidoPorPrefijo.faltan
