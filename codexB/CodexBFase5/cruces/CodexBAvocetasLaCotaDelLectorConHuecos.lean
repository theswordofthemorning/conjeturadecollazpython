import CodexBAvocetasLaCuentaDeTodosLosPrefijos

/- Codex B · R1505 · Avocetas. Un lector finito que sólo acepta ganadores sin plazo reconoce a lo sumo una fracción exponencialmente pequeña en largos múltiplos de cierto bloque. -/
namespace CodexBAvocetasLaCotaDelLectorConHuecos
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
open CodexBAvocetasLaCuentaDeTodosLosPrefijos (prefijos cuenta)

open Classical in
noncomputable def valores (F : ℕ → Prop) (N : ℕ) := (range N).filter F

theorem pocos (p : 1<b) (t : Finito b f₀) (h : Huecos f₀) :
    ∃D>1,∃m,D=b^m ∧ ∀j,(valores f₀ (D^j)).card≤(D-1)^j := by
  classical
  obtain ⟨A,q,B,a⟩ := hueco (by omega : 0<b) t h
  let m := A+B
  have r : A+B<b^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p m)
  refine ⟨b^m,by omega,m,rfl,fun j=>?_⟩
  have g : valores f₀ ((b^m)^j)⊆prefijos b f₀ (b^m) j := by
    intro n w
    obtain ⟨v,l⟩ := mem_filter.mp w
    exact mem_filter.mpr ⟨v,propio b l⟩
  exact (card_le_card g).trans (cuenta q r a rfl _)

theorem acepta (p : 1<b) (a : 0<d) (t : Finito b f₀) (v : ∀n,f₀ n → Solo d n) :
    ∃D>1,∃m,D=b^m ∧ ∀j,(valores f₀ (D^j)).card≤(D-1)^j :=
  pocos p t (hereda (huecos a) v)

end CodexBAvocetasLaCotaDelLectorConHuecos
#print axioms CodexBAvocetasLaCotaDelLectorConHuecos.pocos
#print axioms CodexBAvocetasLaCotaDelLectorConHuecos.acepta
