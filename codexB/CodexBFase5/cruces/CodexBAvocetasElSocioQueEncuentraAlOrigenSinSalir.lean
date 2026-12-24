import CodexBAvocetasAjustarElOrigenLibreDeTres

/- Codex B · R1565 · Avocetas. De una base libre de tres se extrae una progresión en que un socio menor llega al origen mismo en una fecha fija. -/
namespace CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir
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
open CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso (uniforme)
open CodexBAvocetasUnaProgresionEntreDosCotas (acotada)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (completo)
open CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia (Iguales mismas repite)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria cuenta)
open Reinicios (peso alzar)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas (cara)
open CodexBPasoTernario (ajusta)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (cancela)
open CodexBAvocetasLaParteImparYUnaDivisionElegida (divide impar regula)
open CodexBAvocetasUnaBajadaDentroDeCualquierProgresion (dentro)
open CodexBAvocetasAjustarElOrigenLibreDeTres (ajustada_cero)

theorem menor_cero (g : 3*2^s*2^h<3^h) (e : 2^s*n+1=3^h*b) :
    2^h*b<n+1 := by
  have l : 2^s*n+1≤3*2^s*(n+1) := by
    have u : 0<2^s := by positivity
    rw [mul_add]
    nlinarith only [u,Nat.zero_le (2^s*n)]
  refine Nat.lt_of_mul_lt_mul_left (show 3^h*(2^h*b)<3^h*(n+1) from ?_)
  calc
    _ = (2^s*n+1)*2^h := by rw [e];ring
    _ ≤ 3*2^s*(n+1)*2^h := Nat.mul_le_mul_right _ l
    _ = 3*2^s*2^h*(n+1) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right g (Nat.succ_pos _)

theorem socio (h : 2^s*n+1=3^(2*(s+2))*b) : Cita n 0 (2*(s+2)+s) := by
  have u : 0<b := by
    by_contra! c
    rw [show b=0 by omega,mul_zero] at h
    omega
  let r := 2*(s+2)
  have w : 0<2^r*b := by positivity
  have l := menor_cero (largo s) h
  have e := salida (n:=2^r*b-1) (show 2^r*b-1+1=2^r*b by omega)
  have j : iterar r (2^r*b-1)=2^s*n := by
    dsimp [r] at e ⊢
    omega
  change Cita n 0 (r+s)
  refine ⟨2^r*b-1,by dsimp [r] at *;omega,?_⟩
  rw [sumar,j,(ceros ..).1,iterar]

theorem cero (p : 0<A) (t : ¬3∣B) :
    ∃C>0,∃b k,∀q,Cita (A*(C*q+b)+B) 0 k := by
  obtain ⟨s,b,_,u⟩ := ajustada_cero p (by omega : B%3≠0)
  refine ⟨3^(2*(s+2)),by positivity,b,2*(s+2)+s,fun q=>?_⟩
  obtain ⟨z,h⟩ := u q
  exact socio h

end CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir
#print axioms CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir.menor_cero
#print axioms CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir.socio
#print axioms CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir.cero
