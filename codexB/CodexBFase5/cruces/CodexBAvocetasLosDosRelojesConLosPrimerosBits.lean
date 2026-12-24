import CodexBAvocetasElNumeroSublinealDeRivales

/- Codex B · R1846 · Avocetas. Para cualquier par de plazos se preservan todas las respuestas y todas las esquinas consultando sólo los rivales del sondeo. -/
namespace CodexBAvocetasLosDosRelojesConLosPrimerosBits
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta bajo tres)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio (techo candidato lista_corta obtiene localiza cuenta_candidatos)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos)
open CodexBAvocetasDiecinueveVeinteavos (sumaTotal raiz potencia)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero (prefijo proporcion firma radio intervalo)
open CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival (bits rango resta candidato_unico residuos entra)
open CodexBAvocetasElNumeroSublinealDeRivales (sondeo apto cuenta veinte)

def prueba (n y K : ℕ) :=
  ∃k≤K,∃x∈sondeo n y k,x<n ∧ iterar k x=y

def recorre (n D K : ℕ) := ∃d≤D,prueba n (iterar d n) K

theorem hay (n y K : ℕ) : prueba n y K ↔ ∃k≤K,∃x<n,iterar k x=y := by
  constructor
  · rintro ⟨k,l,x,_,a,e⟩
    exact ⟨k,l,x,a,e⟩
  intro t
  obtain ⟨k,l,x,m⟩ := minimo t
  exact ⟨k,l,x,apto m,m.1,m.2.1⟩

theorem todas (n D K : ℕ) : recorre n D K ↔ Dentro n D K := by
  simp only [recorre,hay,Dentro,Cita]

theorem esquinas (n d k : ℕ) : Esquina n d k ↔
    recorre n d k ∧ ∀i≤d,∀j≤k,recorre n i j → i=d ∧ j=k := by
  simp only [todas]
  exact CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.minima

end CodexBAvocetasLosDosRelojesConLosPrimerosBits
#print axioms CodexBAvocetasLosDosRelojesConLosPrimerosBits.hay
#print axioms CodexBAvocetasLosDosRelojesConLosPrimerosBits.todas
#print axioms CodexBAvocetasLosDosRelojesConLosPrimerosBits.esquinas
