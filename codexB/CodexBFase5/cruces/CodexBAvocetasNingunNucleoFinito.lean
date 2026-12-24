import CodexBAvocetasLaCotaDelLectorConHuecos

/- Codex B · R1506 · Avocetas. En cualquier base de numeración la prueba frente a rivales sin plazo tiene infinitas respuestas residuales distintas. -/
namespace CodexBAvocetasNingunNucleoFinito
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
open CodexBAvocetasLaCotaDelLectorConHuecos (valores acepta)

theorem binomio (A j : ℕ) : (A+j)*A^j≤A*(A+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ (A+1),←mul_assoc A]
    calc
      _ ≤ (A+j)*A^j*(A+1) := by
        have t : (A+(j+1))*A≤(A+j)*(A+1) := by nlinarith
        convert Nat.mul_le_mul_right (A^j) t using 1 <;> ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem distancia (p : 1<D) (l : C*(D-1)≤j) :
    C*(D-1)^j<D^j := by
  have u : 0<D-1 := by omega
  have h := binomio (D-1) j
  rw [Nat.sub_add_cancel (by omega : 1≤D)] at h
  have t : (D-1)*C<D-1+j := by rw [mul_comm];omega
  refine Nat.lt_of_mul_lt_mul_left (show (D-1)*(C*(D-1)^j)<(D-1)*D^j from ?_)
  rw [←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right t (by positivity)).trans_le h

theorem no_finito (p : 1<b) (t : 0<d) (h : ∀n,0<n → (f₀ n ↔ Solo d n)) : ¬Finito b f₀ := by
  classical
  intro v
  have a (n : ℕ) (w : f₀ n) : Solo d n := by
    rcases Nat.eq_zero_or_pos n with r|r
    · intro x l;omega
    exact (h n r).mp w
  obtain ⟨D,l,_,_,r⟩ := acepta p t v a
  let j := factor d*(D-1)+plazo d
  have x : 2^(plazo d)≤D^j := Nat.pow_le_pow_left l (plazo d) |>.trans
    (Nat.pow_le_pow_right (by omega : 0<D) (by dsimp [j];omega))
  have q : libres d (D^j)⊆valores f₀ (D^j) := by
    intro n g
    obtain ⟨⟨u,b⟩,m⟩ := sin.mp g
    exact mem_filter.mpr ⟨mem_range.mpr b,(h n u).mpr m⟩
  exact (densidad t x).not_ge ((Nat.mul_le_mul_left (factor d)
    ((card_le_card q).trans (r j))).trans (distancia l (by dsimp [j];omega)).le)

end CodexBAvocetasNingunNucleoFinito
#print axioms CodexBAvocetasNingunNucleoFinito.binomio
#print axioms CodexBAvocetasNingunNucleoFinito.distancia
#print axioms CodexBAvocetasNingunNucleoFinito.no_finito
