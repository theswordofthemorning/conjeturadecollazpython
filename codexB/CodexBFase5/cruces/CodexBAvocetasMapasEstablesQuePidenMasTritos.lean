import CodexBAvocetasDosExtremosFijanLosDosPlanos
import CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis

/- Codex B · R2130 · Avocetas. Con fallos arbitrariamente altos a
fecha dieciséis se obtienen dos planos estables. La primera fila aún
falla en la precisión pedida y se cubre al refinarla. A veintiséis
ya hay una regla sin tritos extra. -/
namespace CodexBAvocetasMapasEstablesQuePidenMasTritos
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Huecos divide positivo negativo)
open CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija (cola)
open CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso (rapida suficiente)
open CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis (fuerza)
open CodexBAvocetasDosExtremosFijanLosDosPlanos (Estables planos)

def cumbre (U : ℕ) := U+cola (U+1)
def Testigo (x U : ℕ) :=
  Huecos x 16 U ∧ Unica x 16 (cumbre U) ∧ Unica x 26 2 ∧ Estables x 26 (cumbre U)

variable {x U : ℕ}

theorem tramo (p : 2≤x) (o : x%2=1) (l : 2≤U) (h : Huecos x 16 U) :
    ∃t,Testigo (x+modulo 16 U*t) U := by
  obtain ⟨q,_,_,_,_,g⟩ := rapida (D:=16) (by decide) o U
  have a : Unica (x+modulo 16 U*q) 16 (cumbre U) := suficiente (by decide) g
  obtain ⟨j,_,b⟩ := fuerza (show 2≤x+modulo 16 U*q by omega) (cumbre U)
  have e := positivo a le_rfl le_rfl (dvd_mul_right _ j)
  have f : 16≤26 := by decide
  have u : U≤cumbre U := Nat.le_add_right ..
  have v := l.trans u
  obtain ⟨n,z⟩ := planos f v e b
  have d : modulo 16 U ∣ modulo 16 U*q+modulo 16 (cumbre U)*j+
      modulo 26 (cumbre U)*n :=
    dvd_add (dvd_add (dvd_mul_right _ q) (dvd_mul_of_dvd_left (divide le_rfl u) _))
      (dvd_mul_of_dvd_left (divide f u) _)
  obtain ⟨t,w⟩ := d
  refine ⟨t,negativo h le_rfl le_rfl (dvd_mul_right _ t),?_⟩
  rw [←w,←add_assoc,←add_assoc]
  exact ⟨positivo e le_rfl le_rfl (dvd_mul_of_dvd_left (divide f le_rfl) _),
         positivo b le_rfl le_rfl (dvd_mul_of_dvd_left (divide le_rfl v) _),z⟩

end CodexBAvocetasMapasEstablesQuePidenMasTritos
#print axioms CodexBAvocetasMapasEstablesQuePidenMasTritos.tramo
