import CodexBAvocetasLaListaFinitaYElPesoFinal

/- Codex B · R830 · Avocetas. La finitud se separa en una cota para pendientes distintas y otra para los exponentes de una sola sucesión. Se demuestra la equivalencia sin postular ninguna de las dos. -/
namespace CodexBAvocetasLaPreguntaDeUnSoloExponente
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

open CodexBAvocetasCuandoCoincidenLasPendientes (Igual Local datos limites desfase reduce)
variable {y v m : ℕ}

open CodexBAvocetasDosPosibilidadesLocales (Opciones clasifica segunda)
variable {e : ℕ}

open CodexBAvocetasUnViajeroPorExponente (objetivo prefijo viajero Llega necesario)

open CodexBAvocetasElExponenteQueNoCambia (E tope altura raiz)
open CodexBAvocetasDeLaLlegadaAlTablero (previo suficiente)
open CodexBAvocetasDosCotasParaElExponente (alto bajo acotado)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja)
open CodexBAvocetasUnaSumaPorOrigen (Firma valida)

open CodexBAvocetasLaListaFinitaYElPesoFinal (Finita Acotados lista desde)

def Distintas := ∃ H, ∀ K w x p q r s t, Caso K w x p q r s t → ¬Igual K w x r s t → K≤H
def Pocos := ∃ B, ∀ e K, Llega e K → e≤B

theorem exponente (h : Llega e K) :
    E K (previo e K) (viajero e)=e := by
  have := h.2
  unfold E previo
  omega

theorem cota (f : Acotados) : Pocos := by
  obtain ⟨B,g⟩ := desde f
  refine ⟨B,fun e K h=>?_⟩
  have b := g _ _ _ (suficiente h)
  rwa [exponente h] at b

theorem cubre (d : Distintas) (g : Pocos) : Acotados := by
  obtain ⟨H,h⟩ := d
  obtain ⟨B,b⟩ := g
  refine ⟨max H (4*B+2),fun K w x a=>?_⟩
  rcases Nat.eq_zero_or_pos K with rfl|l
  · omega
  obtain ⟨p,q,r,s,t,u⟩ := orienta l a
  by_cases v : Igual K w x r s t
  · have z := (necesario u v).2.1
    have := b _ _ z
    have := bajo z
    omega
  exact (h K w x p q r s t u v).trans (le_max_left ..)

theorem separa : Finita ↔ Distintas ∧ Pocos := by
  rw [lista]
  constructor
  · intro a
    refine ⟨?_,cota a⟩
    obtain ⟨H,h⟩ := a
    exact ⟨H,fun _ _ _ _ _ _ _ _ g _=>h _ _ _ g.origen⟩
  exact fun h=>cubre h.1 h.2

theorem reduccion (d : Distintas) : Finita ↔ Pocos := by
  rw [separa,and_iff_right d]

local instance (e K : ℕ) : Decidable (Llega e K) := by unfold Llega;infer_instance

def comprueba (e : ℕ) := (List.range (4*e+3)).any fun k=>decide (Llega e k)

theorem decide_uno (e : ℕ) : comprueba e=true ↔ ∃ K, Llega e K := by
  simp only [comprueba,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨fun ⟨k,_,z⟩=>⟨k,z⟩,fun ⟨k,z⟩=>⟨k,Nat.lt_succ_of_le (bajo z),z⟩⟩

theorem final (d : Distintas) : Finita ↔ ∃ B, ∀ e>B, comprueba e=false := by
  rw [reduccion d]
  constructor
  · rintro ⟨B,g⟩
    refine ⟨B,fun e l=>Bool.eq_false_iff.mpr (fun f=>?_)⟩
    obtain ⟨k,h⟩ := (decide_uno e).mp f
    exact l.not_ge (g e k h)
  rintro ⟨B,g⟩
  refine ⟨B,fun e k f=>le_of_not_gt (fun h=>?_)⟩
  exact Bool.eq_false_iff.mp (g e h) ((decide_uno e).mpr ⟨k,f⟩)

end CodexBAvocetasLaPreguntaDeUnSoloExponente
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.exponente
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.cota
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.cubre
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.separa
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.reduccion
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.decide_uno
#print axioms CodexBAvocetasLaPreguntaDeUnSoloExponente.final
