import CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion

/- Codex B · R1850 · Avocetas. El período de cada rectángulo y de todas sus esquinas se reduce a dos elevado a D por tres elevado a los tritos del plazo rival. -/
namespace CodexBAvocetasElPeriodoReducidoDeLosDosRelojes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace empate)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial opcion existe_inicial cola razon)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos acota mon sube_peso exceso)
open CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion (paga arriba abajo traslada)

def paso (D g : ℕ) := 2^D*3^tritos g

theorem trozo (a : d≤D) (q : ℕ) :
    ∃t,paso D g*q=2^d*t ∧ 3^tritos g∣t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  refine ⟨3^tritos g*(2^u*q),?_,dvd_mul_right ..⟩
  rw [paso,pow_add];ring

theorem fecha (a : d≤D) (l : K≤d+g) (q : ℕ) :
    Busca (n+paso D g*q) d K ↔ Busca n d K := by
  obtain ⟨t,v,e⟩ := trozo (g:=g) a q
  rw [v]
  exact traslada l e

theorem ventana (a : d≤D) (l : k≤K) (q : ℕ) :
    Gana (n+paso D K*q) d k ↔ Gana n d k := by
  change (∃i≤d,Busca (n+paso D K*q) i k) ↔ (∃i≤d,Busca n i k)
  exact exists_congr fun i=>and_congr_right fun t=>fecha (t.trans a) (by omega) q

theorem misma_ventana (s : Seguro n H) (a : D≤H) (l : K≤H) (q : ℕ) :
    Mismas D K n (n+paso D K*q) := by
  intro d u k v
  rw [real s (show n≤n+paso D K*q by omega) d (u.trans a) k (v.trans l),
    real s le_rfl d (u.trans a) k (v.trans l),ventana u v q]

theorem igual_esquina (s : Seguro n H) (a : D≤H) (l : K≤H)
    (u : d≤D) (v : k≤K) (q : ℕ) :
    Esquina (n+paso D K*q) d k ↔ Esquina n d k :=
  misma (misma_ventana s a l q) u v

end CodexBAvocetasElPeriodoReducidoDeLosDosRelojes
#print axioms CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.trozo
#print axioms CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.fecha
#print axioms CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.ventana
#print axioms CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.misma_ventana
#print axioms CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.igual_esquina
