import CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos

/- Codex B · R1828 · Avocetas. El menor cociente contra uno de los bordes fijos da un certificado del plazo exacto a cualquier largo. -/
namespace CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo
open Finset
open CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito (Grupo encadena)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase rango)
open CodexBAvocetasDosCortesNuevosEnCadaPaso (rejilla estan origen)
open CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion (Clave acuerdan acuerdo acota encuentra)
open CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha (Desde Exacta cuenta frecuente)
open CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla (Tabla misma)
open CodexBAvocetasCadaTablaPermiteRecuperarSuClave (exacta cuenta_tablas)
open CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo (bloque juntar lectura_completa equivalente tres cuenta_bloques)
variable {h i j k n p q r s t B H L P : ℕ}
variable {X : Type}
open CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun (todos calendario rompe sin_periodo)
open CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi (rev)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho inferior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo alcanza)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo)
variable {d e a b : ℕ}
variable {α β θ η ω δ : ℚ}
open CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros (Reserva cabe sube separa mueve)
open CodexBAvocetasElPlazoParaVisitarTodasLasCeldas (Cubre intervalo protege cubierta)
open CodexBAvocetasLaParejaQueImpideReducirElPlazo (estrecho necesario exacto)
open CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos (puntos pasa columnas escudo controla serie tramo)
open CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos (cuatro seis doce setenta)
open CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos (cuatrocientos quinientos mil)
open CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos (mil_seiscientos salto)

def parejas (h : ℕ) := ((insert (1/3) (rejilla h)) ×ˢ rejilla h).filter
  fun x=>x.1<x.2 ∧ (x.1=1/3 ∨ x.2=1 ∨ x.1=4/5 ∨ x.2=4/5)

def razon (x : ℚ × ℚ) := x.2/x.1

theorem minimiza (h : ℕ) :
    ∃x∈parejas h,∀y∈parejas h,razon x≤razon y := by
  have t : (1/3,1)∈parejas h := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self ..,origen h⟩,by norm_num,Or.inl rfl⟩
  obtain ⟨x,u⟩ := ( (parejas h).image razon ).min'_mem
    ⟨_,mem_image_of_mem razon t⟩ |> mem_image.mp
  exact ⟨x,u.1,fun y r=>u.2.trans_le (min'_le _ _ (mem_image_of_mem _ r))⟩

theorem garantia {f : ℕ → X} (e : Exacta B h f) (p : 0<h)
    (u : (α,β)∈parejas h) (t : ∀y∈parejas h,razon (α,β)≤razon y)
    (z : Ancho α β a r b s) : Cubre B f L ↔ techo α β a r b s≤L := by
  obtain ⟨m,l,_⟩ := mem_filter.mp u
  obtain ⟨c,g⟩ := mem_product.mp m
  apply exacto e c g l z
  intro x v
  have q : (4/5:ℚ)∈rejilla h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact mem_insert_of_mem (mem_insert_self ..)
  have r := (estan v).1
  have y : 0<x := by linarith
  have w := t (1/3,x) (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_insert_self ..,v⟩,r,Or.inl rfl⟩)
  change β/α≤x/(1/3) at w
  refine ⟨by linarith,fun j=>?_,fun j=>?_,fun j=>?_⟩
  · exact (le_div_iff₀ y).mp (t (x,1) (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_insert_of_mem v,origen h⟩,j,Or.inr (Or.inl rfl)⟩))
  · exact (le_div_iff₀ y).mp (t (x,4/5) (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_insert_of_mem v,q⟩,j,Or.inr (Or.inr (Or.inr rfl))⟩))
  exact (le_div_iff₀ (by norm_num : (0:ℚ)<4/5)).mp (t (4/5,x) (mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_insert_of_mem q,v⟩,j,Or.inr (Or.inr (Or.inl rfl))⟩))

end CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo
#print axioms CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo.minimiza
#print axioms CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo.garantia
