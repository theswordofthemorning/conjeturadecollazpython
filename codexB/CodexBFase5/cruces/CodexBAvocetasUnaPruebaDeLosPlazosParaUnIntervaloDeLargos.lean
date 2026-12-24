import CodexBAvocetasLaParejaQueImpideReducirElPlazo

/- Codex B · R1824 · Avocetas. Para un intervalo de largos se certifican los dos extremos y se transporta la misma respuesta a todos los intermedios. -/
namespace CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos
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

def puntos : ℕ → ℚ → List ℚ
  | 0,_ => []
  | n+1,x => x :: puntos n (rev x)

theorem pasa (n : ℕ) (x : ℚ) :
    puntos (n+1) x=x :: (puntos n x).map rev := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change x :: puntos (n+1) (rev x)=x :: (x :: puntos n (rev x)).map rev
    rw [List.map_cons,ih]

theorem columnas (h : ℕ) (x : ℚ) :
    x∈rejilla h ↔ x∈puntos (h+1) 1 ∨ x∈puntos h (4/5) := by
  induction h generalizing x with
  | zero => simp [rejilla,puntos]
  | succ h ih =>
    rw [rejilla,mem_insert,mem_insert,mem_image,pasa (h+1) 1,pasa h (4/5)]
    simp only [ih,List.mem_cons,List.mem_map]
    aesop

def escudo (ω : ℚ) (h : ℕ) :=
  (puntos (h+1) 1 ++ puntos h (4/5)).all fun x=>
    decide (ω≤3*x ∧ (x<1 → ω*x≤1) ∧ (x<4/5 → ω*x≤4/5) ∧ (4/5<x → ω*(4/5)≤x))

theorem controla (w : escudo ω h=true) (x : ℚ) (l : x∈rejilla h) : Reserva ω x := by
  rw [escudo,List.all_eq_true] at w
  unfold Reserva
  exact of_decide_eq_true (w x (List.mem_append.mpr ((columnas h x).mp l)))

theorem serie (i : h≤k) (u : α∈insert (1/3) (rejilla h)) :
    α∈insert (1/3) (rejilla k) := by
  rw [mem_insert] at u ⊢
  exact Or.imp_right (fun m=>sube m i) u

theorem tramo {f : ℕ → X} (e : Exacta B h f) (l : i≤h) (t : h≤j)
    (u : α∈insert (1/3) (rejilla i)) (v : β∈rejilla i) (a₁ : α<β)
    (z : Ancho α β a r b s) (g : escudo (β/α) j=true) :
    Cubre B f L ↔ techo α β a r b s≤L :=
  exacto e (serie l u) (sube v l) a₁ z (fun x m=>controla g x (sube m t))

end CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos
#print axioms CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.pasa
#print axioms CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.columnas
#print axioms CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.controla
#print axioms CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.serie
#print axioms CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.tramo
