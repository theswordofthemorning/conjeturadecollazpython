import CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun

/- Codex B · R1821 · Avocetas. Si cada extremo se separa de los dos iniciales por el factor indicado, cualquier pareja de extremos se separa por ese mismo factor. -/
namespace CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros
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

def Reserva (ω θ : ℚ) :=
  ω≤3*θ ∧ (θ<1 → ω*θ≤1) ∧ (θ<4/5 → ω*θ≤4/5) ∧ (4/5<θ → ω*(4/5)≤θ)

theorem cabe (u : θ∈rejilla h) : θ∈rejilla (h+1) := by
  induction h generalizing θ with
  | zero =>
    rw [rejilla,mem_singleton] at u
    rw [u]
    exact origen _
  | succ h ih =>
    rw [rejilla,mem_insert,mem_insert,mem_image] at u
    rw [rejilla,mem_insert,mem_insert,mem_image]
    rcases u with rfl|rfl|⟨x,t,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr ⟨x,ih t,rfl⟩)

theorem sube (u : θ∈rejilla h) (l : h≤k) : θ∈rejilla k := by
  induction k, l using Nat.le_induction with
  | base => exact u
  | succ _ _ ih => exact cabe ih

theorem mueve (p : 1<ω) (u : α∈rejilla h) (v : β∈rejilla h)
    (z : Reserva ω β) (c : α<β → ω*α≤β) (t : rev α<rev β) :
    ω*rev α≤rev β := by
  have l := (estan u).1
  have r := (estan u).2
  have m := (estan v).2
  have g : ω*α≤ω := mul_le_of_le_one_right (by linarith) r
  rw [rev,rev] at t ⊢
  split_ifs at t ⊢
  · linarith [c (by linarith)]
  · exfalso
    linarith
  · linarith [z.1]
  linarith [c (by linarith)]

theorem separa (p : 1<ω) (z : ∀x∈rejilla h,Reserva ω x)
    (u : α∈rejilla h) (v : β∈rejilla h) (l : α<β) :
    ω*α≤β := by
  induction h generalizing α β with
  | zero =>
    rw [rejilla,mem_singleton] at u v
    linarith
  | succ h ih =>
    have a := z _ u
    have b := z _ v
    have s := (estan v).2
    rw [rejilla,mem_insert,mem_insert,mem_image] at u v
    rcases u with rfl|rfl|⟨x,f,rfl⟩
    · linarith
    · exact b.2.2.2 l
    rcases v with rfl|rfl|⟨y,g,rfl⟩
    · exact a.2.1 l
    · exact a.2.2.1 l
    have q : ∀x∈rejilla h,Reserva ω x := fun _ t=>z _ (cabe t)
    exact mueve p f g (q _ g) (ih q f g) l

end CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros
#print axioms CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros.cabe
#print axioms CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros.sube
#print axioms CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros.mueve
#print axioms CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros.separa
