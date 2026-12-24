import CodexBAvocetasElSocioSePuedeBajarUnBloque

/- Codex B · R1525 · Avocetas. Por encima del primer bloque se conserva en las dos direcciones que el socio sea estrictamente menor. -/
namespace CodexBAvocetasLaMismaComparacionTrasElTraslado
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte completo)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis pequeno cruce orden)
open CodexBAvocetasElTrasladoComunDelDestino (salto veces cambio factor traslado producto socio)
open CodexBAvocetasElSocioSePuedeBajarUnBloque (baja)

theorem mismo (a : k≤H) (l : d≤H) (u : paso H≤n)
    (e : iterar k x=iterar d n) :
    x+cambio H d n k (peso k x)<n+paso H ↔ x<n := by
  have v : 0<2^d*3^peso k x := by positivity
  have t := producto (n:=n) (k:=k) l ((pocos k x).trans a)
  constructor
  · intro h
    by_contra! j
    have r := orden l a (u.trans j) j e.symm
    have s : paso H≤cambio H d n k (peso k x) :=
      Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ r).trans_eq t.symm) v
    omega
  intro h
  have r := orden a l u h.le e
  have s : cambio H d n k (peso k x)≤paso H :=
    Nat.le_of_mul_le_mul_left (t.trans_le (Nat.mul_le_mul_right _ r)) v
  omega

theorem equivale (a : k≤H) (l : d≤H) (u : paso H≤n) :
    (∃x<n+paso H,iterar k x=iterar d (n+paso H)) ↔ (∃x<n,iterar k x=iterar d n) := by
  constructor
  · rintro ⟨x,t,e⟩
    obtain ⟨y,h,r⟩ := baja a l u e
    exact ⟨y,(mismo a l u h).mp (r ▸ t),h⟩
  rintro ⟨x,t,e⟩
  exact ⟨_,(mismo a l u e).mpr t,socio a e l⟩

end CodexBAvocetasLaMismaComparacionTrasElTraslado
#print axioms CodexBAvocetasLaMismaComparacionTrasElTraslado.mismo
#print axioms CodexBAvocetasLaMismaComparacionTrasElTraslado.equivale
