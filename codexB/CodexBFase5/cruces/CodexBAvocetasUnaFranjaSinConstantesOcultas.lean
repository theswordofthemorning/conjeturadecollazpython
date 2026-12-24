import CodexBAvocetasColasQueOcupanPocoTablero

/- Codex B · R863 · Avocetas. El ancho puede crecer tan lentamente como se quiera. Basta tomar el logaritmo binario entero de d. Todo se decide con d y q finitos. -/
namespace CodexBAvocetasUnaFranjaSinConstantesOcultas
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo)
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasTramosDisjuntosDelTablero (Tramos)
open CodexBAvocetasTramosEnUnaFibraTernaria (Salida cantidad)
open CodexBAvocetasUnaExponencialConElPesoFijado (fijo)
open CodexBAvocetasUnaFibraDePesoCercanoAlCuarto (amplia)
open CodexBAvocetasColumnas (Invariantes Distingue columnas)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasFranjas (coloca)
open CodexBAvocetasAnchoIndependienteDeLasClases (Frecuencia depende)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a m d L R q B n i w y s : ℕ} {G : Tabla}

open CodexBAvocetasUnMargenFijoDebajoDelCuarto (ConPeso prefijado)
open CodexBAvocetasParidad (elige estable extremo bit)
open CodexBAvocetasPreguntas (numero marca separa conserva)
open CodexBAvocetasCuantosHuecosQuedanParaSiempre (sin_amarre)
open CodexBAvocetasDecision (acierta tablero)
open CodexBAvocetasCobertura (todos_los_niveles)
open CodexBAvocetasContarLosTramosSinReunion (inicio vacios ninguno)
open CodexBAvocetasDosQuintosDeExponente (distingue)
open IgualdadIdentitaria (Collatz)
variable {K : ℕ}

open CodexBAvocetasSoloLosTramosQueConfluyen (Filtro mira quedan acepta reconoce acierto)

open CodexBAvocetasSoloUnaFranjaYConHuecos (criterio)

def prueba (a m L d q : ℕ) := acepta a m L (Nat.log 2 d) d q

theorem restringe {S : ℕ} (l : R≤S) (e : acepta a m L S d q=true) :
    acepta a m L R d q=true := by
  have g : quedan a m L R d q ⊆ quedan a m L S d q := by
    intro i h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨b,t,z,f⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨b,t,z,f.1,f.2.1.trans (Nat.add_le_add_left l _),f.2.2⟩,v⟩
  exact decide_eq_true ((Nat.pow_le_pow_left (card_le_card g) 5).trans (of_decide_eq_true e))

theorem cualquiera (p : 0<m) (a L : ℕ) :
    Collatz ↔ ∀ R H, ∃ d≥H, ∃ q, acepta a m L R d q=true := by
  constructor
  · intro g R H
    obtain ⟨q,t⟩ := todos_los_niveles p g a L H
    exact ⟨H,le_rfl,q,acierto t R⟩
  obtain ⟨R,K,t⟩ := prefijado p 3 a L
  exact fun f=>(criterio t p).mpr (f R)

theorem variable_lenta (p : 0<m) (a L : ℕ) (g : ℕ → ℕ) (u : ∀ R, ∃ N, ∀ d≥N, R≤g d) :
    Collatz ↔ ∀ H, ∃ d≥H, ∃ q, acepta a m L (g d) d q=true := by
  constructor
  · intro h H
    obtain ⟨q,t⟩ := todos_los_niveles p h a L H
    exact ⟨H,le_rfl,q,acierto t _⟩
  intro f
  apply (cualquiera p a L).mpr
  intro R H
  obtain ⟨N,t⟩ := u R
  obtain ⟨d,l,q,e⟩ := f (max H N)
  exact ⟨d,by omega,q,restringe (t d (by omega)) e⟩

theorem logaritmo (p : 0<m) (a L : ℕ) :
    Collatz ↔ ∀ H, ∃ d≥H, ∃ q, prueba a m L d q=true := by
  exact variable_lenta p a L (Nat.log 2)
    (fun R=>⟨2^R,fun _ b=>Nat.le_log_of_pow_le (by decide) b⟩)

end CodexBAvocetasUnaFranjaSinConstantesOcultas
#print axioms CodexBAvocetasUnaFranjaSinConstantesOcultas.restringe
#print axioms CodexBAvocetasUnaFranjaSinConstantesOcultas.cualquiera
#print axioms CodexBAvocetasUnaFranjaSinConstantesOcultas.variable_lenta
#print axioms CodexBAvocetasUnaFranjaSinConstantesOcultas.logaritmo
