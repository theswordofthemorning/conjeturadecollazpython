import CodexBAvocetasLaMismaComparacionTrasElTraslado

/- Codex B · R1526 · Avocetas. El período común seis a la H sirve para todos los cortes de la prueba hasta H y para cada respuesta del perfil estimado a partir del primer bloque completo. -/
namespace CodexBAvocetasElPeriodoDeLaPruebaConCorte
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
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)

theorem prueba (l : d≤H) (u : paso H≤n) :
    Espera d H (n+paso H) ↔ Espera d H n := by
  constructor
  · intro t x a k b e
    obtain ⟨y,v,h⟩ := (equivale b l u).mpr ⟨x,a,e⟩
    exact t y v k b h
  intro t x a k b e
  obtain ⟨y,v,h⟩ := (equivale b l u).mp ⟨x,a,e⟩
  exact t y v k b h

theorem periodo (u : paso H≤n) (d : ℕ) :
    Estima H d (n+paso H) ↔ Estima H d n := by
  by_cases h : d<H
  · rw [Estima,Estima,prueba h.le u]
  simp [Estima,h]

theorem todos (l : paso H≤n) (k d : ℕ) :
    Estima H d (n+paso H*k) ↔ Estima H d n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc,periodo (l.trans (Nat.le_add_right ..)),ih]

end CodexBAvocetasElPeriodoDeLaPruebaConCorte
#print axioms CodexBAvocetasElPeriodoDeLaPruebaConCorte.prueba
#print axioms CodexBAvocetasElPeriodoDeLaPruebaConCorte.periodo
#print axioms CodexBAvocetasElPeriodoDeLaPruebaConCorte.todos
