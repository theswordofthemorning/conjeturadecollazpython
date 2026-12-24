import CodexBAvocetasLaMismaEscalaParaTodaLaRacha

/- Codex B · R1140 · Avocetas. Con una lista consecutiva de distancias cuyo peso es suficiente, se obtiene un tramo de pago imposible para el plazo dado. El orden de los índices se invierte. -/
namespace CodexBAvocetasUnTramoSinParejaParaElCero
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)
open CodexBAvocetasLosExponentesDeUnaCita (Casi cancela cita)
open Real (log)
open CodexBAvocetasDosLogaritmosEnUnaFranja (recta Estrecha estrecha)
open CodexBAvocetasElDeterminanteDeDosEscalas (incompatible)
open CodexBAvocetasUnaDeLasDosFranjasEstaVacia (una)
open CodexBAvocetasLaMismaEscalaParaTodaLaRacha (Aislada falla elige misma)

def Hueco (d L q : ℕ) :=
  ∃ i, 0 < i ∧ i+L<2^d ∧ ∀j≤L, Aislada d (i+j) q

theorem impide (g : Hueco d L q) : tablero 0 1 L d q≠true := by
  intro f
  obtain ⟨i,h,l,b⟩ := g
  obtain ⟨j,c,k,v,u⟩ := (CodexBAvocetasDecision.exacto ..).mp f i h l
  exact b j c (k+1) (by omega) (by omega) u.1

theorem retrocede (h : Hueco d L q) (l : t≤q) : Hueco d L t := by
  obtain ⟨i,u,v,r⟩ := h
  exact ⟨i,u,v,fun j b p g a e=>r j b p g a (CodexBAvocetasCopias.amplia e l)⟩

theorem tramo (b : s+s≤d) (l : 32*(d+t+2)≤2^s) (p : L<e)
    (v : 16*e≤2^(d-(s+s))) (g : ∀j≤L, 16*2^(s+s+t)≤escala (d-(s+s)) (e-j)) :
    Hueco d L (d+t) := by
  obtain ⟨r,a,c,f,u⟩ := misma b l
  have y : e<2^(d-r) :=
    lt_of_lt_of_le (by omega : e<2^(d-(s+s))) (Nat.pow_le_pow_right (by decide) (by omega))
  have w : 2^(d-r)*2≤2^d := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have m : 2^(d-r)+e<2^d := by omega
  refine ⟨2^d-(2^(d-r)+e),by omega,by omega,?_⟩
  intro j h
  have z := u (e-j) (by omega) (g j h)
  unfold indice at z
  rw [Nat.sub_add_cancel f] at z
  rwa [show 2^d-(2^(d-r)+e)+j=2^d-(2^(d-r)+(e-j)) by omega]

end CodexBAvocetasUnTramoSinParejaParaElCero
#print axioms CodexBAvocetasUnTramoSinParejaParaElCero.impide
#print axioms CodexBAvocetasUnTramoSinParejaParaElCero.retrocede
#print axioms CodexBAvocetasUnTramoSinParejaParaElCero.tramo
