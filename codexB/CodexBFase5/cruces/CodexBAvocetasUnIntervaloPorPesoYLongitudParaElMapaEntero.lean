import CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino

/- Codex B · R2099 · Avocetas. Para cualquier par de plazos basta una sola visita, con un intervalo explícito por longitud y peso del visitante. -/
namespace CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro por_esquinas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa origen)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (siempre)
open CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino (Alto Recta prolonga)

def Banda (x Z l p y : ℕ) :=
  0<y ∧ y<x ∧ 2*x≤3*y+1 ∧ p≤l ∧
  3^p*y≤2^l*Z ∧ 3*(2^l*Z)≤3^p*(3*y+p) ∧
  peso l y=p ∧ iterar l y=Z ∧
  ∀i≤l,0 < i → x ≤ iterar i y

variable {x J D K l d k y : ℕ}

theorem acota (e : Recta x J d k y) (a : borde (J+K)<x)
    (t : k≤K) (u : l=k+(J-d)) : Banda x (iterar J x) l (peso l y) y := by
  subst l
  obtain ⟨p,q,r,_,z,f⟩ := e
  have g := siempre a (show k+(J-d)≤J+K by omega) q.le (fun i h=>f i h.le)
  refine ⟨p,q,r,pocos ..,?_,?_,rfl,z,f⟩
  · rw [← z,identidad]
    exact Nat.le_add_right ..
  · rw [← z]
    exact origen g

theorem lista (h : Alto x J) (a : borde (J+K)<x) (t : D≤J) :
    Dentro x D K ↔ ∃l≤J+K,∃p≤l,∃y<x,Banda x (iterar J x) l p y ∧
      ∃d≤D,∃k≤K,l=k+(J-d) ∧ iterar k y=iterar d x := by
  constructor
  · intro b
    obtain ⟨d,q,k,r,e⟩ := (por_esquinas ..).mp b
    obtain ⟨y,m,v⟩ := e.1
    have w := prolonga h (q.trans t) e m v
    exact ⟨k+(J-d),by omega,_,pocos _ y,y,m,acota w a r rfl,d,q,k,r,rfl,v⟩
  rintro ⟨_,_,_,_,y,m,_,d,q,k,r,_,v⟩
  exact ⟨d,q,k,r,y,m,v⟩

end CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero
#print axioms CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero.acota
#print axioms CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero.lista
