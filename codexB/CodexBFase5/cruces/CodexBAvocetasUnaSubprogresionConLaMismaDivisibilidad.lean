import CodexBAvocetasPrepararUnaProgresionDeRivales

/- Codex B · R1498 · Avocetas. En cualquier progresión de paso positivo se puede forzar la divisibilidad buscada en una subprogresión entera. -/
namespace CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad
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
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa fija unidad)

theorem cancela (p : U%3≠0) (h w : ℕ) :
    ∃b,0<b ∧ ∀j,∃z,U*(3^h*j+b)+w=3^h*z := by
  obtain ⟨r,v,_,t⟩ := ajusta (by decide : 1%3≠0) p 0 h
  let b := 2^r*((3^h-1)*w)+3^h
  refine ⟨b,by unfold b;positivity,fun j=>?_⟩
  have u : 3^h-1+1=3^h := Nat.sub_add_cancel (show 0<3^h by positivity)
  refine ⟨U*j+U+w+v*((3^h-1)*w),?_⟩
  dsimp [b]
  calc
    _ = 3^h*(U*j+U)+(2^r*U)*((3^h-1)*w)+w := by ring
    _ = 3^h*(U*j+U)+(3^h-1+1)*w+3^h*v*((3^h-1)*w) := by rw [t];ring
    _ = _ := by rw [u];ring

theorem ajustada (p : 0<A) (B : ℕ) :
    ∃s b,0<b ∧ ∀j,∃z,
      2^s*(3*(A*(3^(2*(s+2))*j+b)+B)+1)+1=3^(2*(s+2))*z := by
  obtain ⟨k,C,rfl,t⟩ := separa p
  obtain ⟨s,w,g⟩ := fija B k
  obtain ⟨b,q,f⟩ := cancela (unidad t s) (2*(s+2)) w
  refine ⟨s,b,q,fun j=>?_⟩
  obtain ⟨z,e⟩ := f j
  refine ⟨3^(k+1)*z,?_⟩
  calc
    _ = 3^(k+1)*(2^s*C)*(3^(2*(s+2))*j+b)+(2^s*(3*B+1)+1) := by rw [pow_succ];ring
    _ = 3^(k+1)*(2^s*C*(3^(2*(s+2))*j+b)+w) := by rw [g];ring
    _ = _ := by rw [e];ring

end CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad
#print axioms CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad.cancela
#print axioms CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad.ajustada
