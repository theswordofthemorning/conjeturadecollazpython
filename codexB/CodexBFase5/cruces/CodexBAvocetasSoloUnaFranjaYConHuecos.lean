import CodexBAvocetasSoloLosTramosQueConfluyen

/- Codex B · R860 · Avocetas. En la franja de R858 aún se puede tolerar que falle una cantidad exponencial de inicios. Los huecos forzados proceden de una única salida común a todos los prefijos. -/
namespace CodexBAvocetasSoloUnaFranjaYConHuecos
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

theorem par (u : Salida a m d w y i)
    (b : lee 3 (elige {0,1,2,3} (marca 1)) (3^w*m) y=true) :
    bit {0,1,2,3} 1 a m d i=true := by
  have h : ∀ j∈({0,1,2,3} : Finset ℕ), j≤3 := by simp
  apply (CodexBAvocetasParidad.cuenta h (marca 1) a m d i).symm.trans
  rw [coloca,columnas (estable _ (conserva 1)) (show Trazo d w (a+m*i) y from u),b]

theorem minimo (h : ConPeso 3 a m L R K) (g : ¬Collatz) :
    ∃ D, ∀ d≥D, ∀ q, 33^d≤K*25^d*(quedan a m L R d q).card := by
  let S : Finset ℕ := {0,1,2,3}
  have o := extremo (by simp [S] : 3∈S) (separa g (by decide : 0<1))
  obtain ⟨D,f⟩ := h _ (estable S (conserva 1)) o
  refine ⟨D,fun d e q=>?_⟩
  obtain ⟨w,y,u,v,c,r,b,N,t,U,l,z,_⟩ := f d e true
  apply t.trans
  apply Nat.mul_le_mul_left
  apply l.trans
  apply card_le_card
  intro i a'
  obtain ⟨p,j,x⟩ := z i a'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),p,j,reconoce u v c r x⟩,
    fun k s=>sin_amarre (par (x k s) b) q⟩

theorem criterio (h : ConPeso 3 a m L R K) (p : 0<m) :
    Collatz ↔ ∀ H, ∃ d≥H, ∃ q, acepta a m L R d q=true := by
  constructor
  · intro g H
    obtain ⟨q,t⟩ := todos_los_niveles p g a L H
    exact ⟨H,le_rfl,q,acierto t R⟩
  intro f
  by_contra g
  obtain ⟨D,t⟩ := minimo h g
  obtain ⟨d,u,q,v⟩ := f (D+(25^5*4)*K^5+1)
  exact (distingue (t d (by omega) q) (by omega)).not_ge (of_decide_eq_true v)

theorem basta (p : 0<m) (a L : ℕ) :
    ∃ R, Collatz ↔ ∀ H, ∃ d≥H, ∃ q, acepta a m L R d q=true := by
  obtain ⟨R,_,h⟩ := prefijado p 3 a L
  exact ⟨R,criterio h p⟩

end CodexBAvocetasSoloUnaFranjaYConHuecos
#print axioms CodexBAvocetasSoloUnaFranjaYConHuecos.par
#print axioms CodexBAvocetasSoloUnaFranjaYConHuecos.minimo
#print axioms CodexBAvocetasSoloUnaFranjaYConHuecos.criterio
#print axioms CodexBAvocetasSoloUnaFranjaYConHuecos.basta
