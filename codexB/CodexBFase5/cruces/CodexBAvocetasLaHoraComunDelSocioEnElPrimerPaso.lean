import CodexBAvocetasDosTestigosQueCierranElDiagrama

/- Codex B · R1556 · Avocetas. Cada progresión contiene otra en que todos los orígenes tienen un socio del primer paso en un mismo plazo finito. -/
namespace CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida (Muchas progresion)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (largo menor)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasDosTestigosQueCierranElDiagrama (basta)

def fin (s : ℕ) := 2*(s+2)+(s+1)

theorem plazo (p : 0<n) (h : 2^s*(3*n+1)+1=3^(2*(s+2))*b) :
    ∃k≤fin s,Cita n 1 k := by
  by_cases q : n%2=0
  · exact ⟨0,Nat.zero_le _,n/2,by omega,by rw [iterar,iterar,iterar,T];split <;> omega⟩
  have t : 2*T n=3*n+1 := by rw [T];split <;> omega
  have u : 0<b := by
    by_contra! c
    rw [show b=0 by omega,mul_zero] at h
    omega
  let r := 2*(s+2)
  have w : 0<2^r*b := by positivity
  have l := menor (largo s) h
  have e := salida (n:=2^r*b-1) (show 2^r*b-1+1=2^r*b by omega)
  have j : iterar r (2^r*b-1)=2^(s+1)*T n := by
    rw [pow_succ,mul_assoc,t]
    dsimp [r] at e ⊢
    omega
  refine ⟨r+(s+1),le_refl _,2^r*b-1,by dsimp [r];omega,?_⟩
  rw [sumar,j,(ceros ..).1,iterar,iterar]

theorem uniforme (a : 0<A) (B : ℕ) :
    ∃C>0,∃D>0,∃K,∀q,∃k≤K,Cita (A*(C*q+D)+B) 1 k := by
  obtain ⟨s,f,p,l⟩ := ajustada a B
  refine ⟨3^(2*(s+2)),by positivity,f,p,fin s,fun q=>?_⟩
  obtain ⟨z,t⟩ := l q
  exact plazo (by positivity) t

end CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso
#print axioms CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso.plazo
#print axioms CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso.uniforme
