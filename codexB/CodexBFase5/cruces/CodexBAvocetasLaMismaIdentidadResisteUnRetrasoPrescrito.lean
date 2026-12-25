import CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita

/- Codex B · R2120 · Avocetas. Un retraso arbitrario entre las dos
fechas es compatible con una igualdad en el primer paso. Para los
6800 cortes se especializa en retraso 618 y 1024 tritos del índice. -/
namespace CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Huecos)
open CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles (excluye)
open CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos (dentro)
open CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija (cola)
open CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso (pasos Linea rapida)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre conserva precio antes)

variable {x D U K : ℕ}

def Demora (x D K : ℕ) :=
  ∀d≤D,∀k≤d+K,¬Cita x d k

def Combinada (x D U K : ℕ) :=
  ∃k≤pasos U,∃y,Linea x D U k y ∧
    ∀t,Demora (x+modulo D (U+cola (U+1))*t) D K

theorem por_reserva (p : borde (D+K)<x) (h : Huecos x D U)
    (b : 2^K<3^U) : Libre x D (D+K) := by
  intro k l z
  obtain ⟨i,a,g⟩ := precio p (Nat.le_add_right ..) l z
  have f : 2^i<2^D*3^U :=
    (Nat.pow_le_pow_right (by decide : 0<2) (a.trans l)).trans_lt
      (by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left b (by positivity))
  obtain ⟨t,_,v⟩ := dentro g f
  exact excluye le_rfl h v

theorem combina (a : 1≤D) (h : x%2=1) (p : borde (D+K)<x)
    (l : Libre x D (D+K)) (b : 2^K<3^U) :
    ∃q<3^(cola (U+1)),Combinada (x+modulo D U*q) D U K := by
  obtain ⟨q,v,k,s,y,g⟩ := rapida a h U
  refine ⟨q,v,k,s,y,g,fun t d f i r=>?_⟩
  have z := conserva p l b (q+3^(cola (U+1))*t)
  have e : modulo D (U+cola (U+1))=modulo D U*3^(cola (U+1)) := by
    rw [modulo,modulo,pow_add,mul_assoc]
  rw [e,add_assoc,mul_assoc (modulo D U),←mul_add]
  exact antes z f r

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

theorem mil_veinticuatro (a : 1≤D) (h : x%2=1) (p : borde (D+618)<x)
    (l : Libre x D (D+618)) :
    ∃q<3^636,Combinada (x+modulo D 390*q) D 390 618 :=
  by
  have t := combina (U:=390) a h p l (by decide +kernel)
  rwa [show cola (390+1)=636 by decide +kernel] at t

theorem parametros : 390+cola 391=1024+2 ∧ pasos 390=1618 ∧
    2^618<3^390 ∧ 3^390<2^619 := by decide +kernel

end CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito
#print axioms CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito.por_reserva
#print axioms CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito.combina
#print axioms CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito.mil_veinticuatro
#print axioms CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito.parametros
