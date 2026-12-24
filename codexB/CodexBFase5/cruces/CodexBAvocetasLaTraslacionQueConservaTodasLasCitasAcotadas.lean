import CodexBAvocetasUnaProgresionEntreDosCotas

/- Codex B · R1558 · Avocetas. El traslado por cualquier múltiplo del período conserva cada reunión de horas exactas en el cuadrado y por ello cada esquina que esté dentro de ese cuadrado. -/
namespace CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas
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

theorem igual (h : paso H≤n) (u : d≤H) (l : k≤H) (q : ℕ) :
    Cita (n+paso H*q) d k ↔ Cita n d k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,←add_assoc]
    exact (equivale l u (h.trans (Nat.le_add_right ..))).trans ih

theorem cara (h : paso H≤n) (u : d≤H) (l : k≤H) (q : ℕ) :
    Esquina (n+paso H*q) d k ↔ Esquina n d k := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(igual h u l q).mp a,fun i x j t v=>
      b i x j t ((igual h (x.trans u) (t.trans l) q).mpr v)⟩
  rintro ⟨a,b⟩
  exact ⟨(igual h u l q).mpr a,fun i x j t v=>
    b i x j t ((igual h (x.trans u) (t.trans l) q).mp v)⟩

theorem completo (h : paso H≤n) (t : Termina n H)
    (q : ℕ) (v : Termina (n+paso H*q) H) (d k : ℕ) :
    Esquina (n+paso H*q) d k ↔ Esquina n d k := by
  constructor
  · intro a
    obtain ⟨u,l⟩ := v _ _ a
    exact (cara h u l q).mp a
  intro a
  obtain ⟨u,l⟩ := t _ _ a
  exact (cara h u l q).mpr a

end CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas
#print axioms CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas.igual
#print axioms CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas.cara
#print axioms CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas.completo
