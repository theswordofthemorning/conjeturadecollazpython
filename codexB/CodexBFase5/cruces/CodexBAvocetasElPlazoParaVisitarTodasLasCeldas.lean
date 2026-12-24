import CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros

/- Codex B · R1822 · Avocetas. La separación común garantiza una visita en cada ventana al código de cualquier fecha pedida. -/
namespace CodexBAvocetasElPlazoParaVisitarTodasLasCeldas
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

def Cubre (B : ℕ) (f : ℕ → X) (L : ℕ) :=
  ∀p,B≤p → ∀n,B≤n → ∃q,n≤q ∧ q<n+L ∧ f q=f p

theorem intervalo (p : 1<ω) (v : θ∈rejilla h) (g : Reserva ω θ) :
    Intervalo (θ/ω) θ := by
  have l := (estan v).1
  have r := (estan v).2
  have a : 0<ω := by linarith
  refine ⟨(le_div_iff₀ a).mpr (by linarith [g.1]),?_,r⟩
  exact (div_lt_iff₀ a).mpr (by nlinarith)

theorem protege (p : 1<ω) (g : ∀x∈rejilla h,Reserva ω x) (v : θ∈rejilla h)
    (t : Dentro (θ/ω) θ q) : Grupo (rejilla h) θ (fase q) := by
  intro y m
  refine ⟨t.2.trans,?_⟩
  intro l
  by_contra! e
  have z := separa p g m v e
  have u := (div_lt_iff₀ (by linarith : 0<ω)).mp t.1
  linarith [mul_le_mul_of_nonneg_left l (by linarith : 0≤ω)]

theorem cubierta {f : ℕ → X} (e : Exacta B h f) (p : 1<ω)
    (g : ∀x∈rejilla h,Reserva ω x) (z : Ajuste ω a r b s)
    (u : (if ω<factor a r*inverso b s then a+b else max a b)≤L) :
    Cubre B f L := by
  intro i l n k
  obtain ⟨θ,t,v⟩ := acota h i
  have h₁ := intervalo p t (g _ t)
  have x : 0<θ := by linarith [(estan t).1]
  have y : θ/(θ/ω)=ω := by
    have a₁ : 0<ω := by linarith
    field_simp
  have z₁ : Ancho (θ/ω) θ a r b s := by rw [Ancho,y];exact z
  obtain ⟨q,m,w,d⟩ := por_debajo h₁ z₁ n
  rw [techo,y] at w
  have o := protege p g t d
  exact ⟨q,m,by omega,((e i q l (by omega)).mpr (acuerdo.mpr
    (fun _ b₁=>(v _ b₁).symm.trans (o _ b₁)))).symm⟩

end CodexBAvocetasElPlazoParaVisitarTodasLasCeldas
#print axioms CodexBAvocetasElPlazoParaVisitarTodasLasCeldas.intervalo
#print axioms CodexBAvocetasElPlazoParaVisitarTodasLasCeldas.protege
#print axioms CodexBAvocetasElPlazoParaVisitarTodasLasCeldas.cubierta
