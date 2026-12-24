import CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso

/- Codex B · R1497 · Avocetas. Se separa el factor de tres del paso y se ajusta una potencia de dos en la parte fija de la progresión. -/
namespace CodexBAvocetasPrepararUnaProgresionDeRivales
open Salidas (T iterar sumar)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)
open CodexBAvocetasInfinitosGanadoresAunSinPlazo (sin_techo)
open CodexBPasoTernario (ajusta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (socio)

theorem separa (p : 0<A) : ∃k C,A=3^k*C ∧ C%3≠0 := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases t : A%3=0
    · obtain ⟨k,C,b,r⟩ := ih (A/3) (by omega) (by omega)
      exact ⟨k+1,C,by rw [pow_succ',mul_assoc,←b];omega,r⟩
    exact ⟨0,A,by simp,t⟩

theorem fija (B k : ℕ) : ∃s w,2^s*(3*B+1)+1=3^(k+1)*w := by
  have t : 0<3^k := by positivity
  have p : (3^(k+1)-1)%3≠0 := by rw [pow_succ'];omega
  obtain ⟨s,v,_,g⟩ := ajusta p (by omega : (3*B+1)%3≠0) 0 (k+1)
  have a : 0<3^(k+1) := by positivity
  exact ⟨s,v+1,by rw [g,mul_add,mul_one];omega⟩

theorem unidad (q : C%3≠0) (s : ℕ) : (2^s*C)%3≠0 := by
  induction s with
  | zero => simpa using q
  | succ s ih => rw [pow_succ',mul_assoc];omega

end CodexBAvocetasPrepararUnaProgresionDeRivales
#print axioms CodexBAvocetasPrepararUnaProgresionDeRivales.separa
#print axioms CodexBAvocetasPrepararUnaProgresionDeRivales.fija
#print axioms CodexBAvocetasPrepararUnaProgresionDeRivales.unidad
