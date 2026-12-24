import CodexBAvocetasUnMargenFijoDebajoDelCuarto

/- Codex B · R859 · Avocetas. El filtro lee únicamente los primeros d pasos de cada sufijo en la progresión. Exige que los L+1 puntos lleguen al mismo y con el mismo peso en la franja prefijada. -/
namespace CodexBAvocetasSoloLosTramosQueConfluyen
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

def Filtro (a m L R d i : ℕ) :=
  let w := peso d (a+m*i)
  let y := iterar d (a+m*i)
  4*w≤d ∧ d≤4*w+R ∧ y%3≠0 ∧ y<3^w ∧
    ∀ k≤L, iterar d (a+m*(i+k))=y ∧ peso d (a+m*(i+k))=w

instance (a m L R d i : ℕ) : Decidable (Filtro a m L R d i) := by
  unfold Filtro
  dsimp only
  infer_instance

def mira (a m L R d : ℕ) := (range (2^d)).filter fun i=>
  0 < i ∧ i+L<2^d ∧ Filtro a m L R d i

def quedan (a m L R d q : ℕ) :=
  (mira a m L R d).filter fun i=>∀ k≤L, acierta q (numero a m d (i+k))=false

def acepta (a m L R d q : ℕ) := decide ((quedan a m L R d q).card^5≤4^d)

theorem reconoce (u : 4*w≤d) (v : d≤4*w+R) (c : y%3≠0) (f : y<3^w)
    (h : ∀ k≤L, Salida a m d w y (i+k)) : Filtro a m L R d i := by
  have e : Trazo d w (a+m*i) y := h 0 (Nat.zero_le _)
  unfold Filtro
  dsimp only
  rw [e.1,e.2]
  exact ⟨u,v,c,f,h⟩

theorem fuera (a m L R d q : ℕ) :
    quedan a m L R d q ⊆ vacios a m L d q := by
  intro i h
  obtain ⟨b,f⟩ := mem_filter.mp h
  obtain ⟨_,t,u,_⟩ := mem_filter.mp b
  exact (inicio ..).mpr ⟨t,u,f⟩

theorem acierto (h : tablero a m L d q=true) (R : ℕ) : acepta a m L R d q=true := by
  have e := fuera a m L R d q
  rw [(ninguno ..).mp h,subset_empty] at e
  simp [acepta,e]

end CodexBAvocetasSoloLosTramosQueConfluyen
#print axioms CodexBAvocetasSoloLosTramosQueConfluyen.reconoce
#print axioms CodexBAvocetasSoloLosTramosQueConfluyen.fuera
#print axioms CodexBAvocetasSoloLosTramosQueConfluyen.acierto
