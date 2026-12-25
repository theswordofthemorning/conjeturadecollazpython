import CodexBAvocetasMenosTritosParaConservarLaAusencia

/- Codex B · R2119 · Avocetas. Una sola visita al destino a fecha
fija se puede decidir por los precios hasta el reloj de la consulta.
La ausencia se hereda por todos los plazos con el mismo retraso. -/
namespace CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita
open Salidas (iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (siempre)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos (dentro)
open CodexBAvocetasMenosTritosParaConservarLaAusencia (baja)

def Libre (x D H : ℕ) := ∀k≤H,¬Cita x D k

variable {x d k H D K U : ℕ}

theorem antes (h : Libre x D (D+K)) (a : d≤D) (b : k≤d+K) :
    ¬Cita x d k := by
  rintro ⟨y,z,e⟩
  exact h (k+(D-d)) (by omega) ⟨y,z,by rw [sumar,e,←sumar,Nat.add_sub_of_le a]⟩

theorem niega (h : Libre x D (D+K)) (l : k≤D+K) (p : borde (D+K)<x) :
    ¬Mejor x D k := by
  rintro ⟨y,e,g⟩
  have u : x≤y := le_of_not_gt fun z=>h k l ⟨y,z,e⟩
  have f := siempre (a:=x) p (Nat.le_add_right D K) le_rfl (by
    intro j b _
    exact le_of_not_gt fun a=>antes h b.le (Nat.zero_le _) ⟨_,a,rfl⟩)
  rcases g with b|⟨_,b⟩
  · exact b.not_ge (orden p (Nat.le_add_right ..) l f le_rfl u e)
  exact b.not_ge u

theorem precio (p : borde H<x) (a : D≤H) (b : k≤H) (v : Cita x D k) :
    ∃i≤k,Mejor x D i := by
  classical
  have z : ∃i,Cita x D i := ⟨k,v⟩
  have l := Nat.find_min' z v
  obtain ⟨y,w,e⟩ := Nat.find_spec z
  have f := siempre p (l.trans b) w.le (by
    intro j t u
    by_contra! c
    exact Nat.find_min z (show Nat.find z-j<Nat.find z by omega)
      ⟨_,c,by rw [←sumar,Nat.add_sub_of_le t.le,e]⟩)
  have r := orden p (l.trans b) a f w.le le_rfl e.symm
  exact ⟨_,l,y,e,r.lt_or_eq.imp_right (fun g=>⟨g,w⟩)⟩

theorem conserva (p : borde (D+K)<x) (h : Libre x D (D+K))
    (b : 2^K<3^U) (q : ℕ) : Libre (x+modulo D U*q) D (D+K) := by
  intro k l z
  obtain ⟨i,a,g⟩ := precio (p.trans_le (Nat.le_add_right ..)) (Nat.le_add_right ..) l z
  have f : 2^i<2^D*3^U :=
    (Nat.pow_le_pow_right (by decide : 0<2) (a.trans l)).trans_lt
      (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left b (by positivity))
  obtain ⟨t,r,v⟩ := dentro g f
  exact niega h ((r.trans a).trans l) p (baja le_rfl q v)

end CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita
#print axioms CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.antes
#print axioms CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.niega
#print axioms CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.precio
#print axioms CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.conserva
