import CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio

/- Codex B · R1842 · Avocetas. Para cada destino basta conservar el rival de menor fecha. Las listas cortas deciden todos los rectángulos y las esquinas. -/
namespace CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste inversa)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}
variable {F : Finset ℕ}
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta sube distinto no_repite bajo tres)
open CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste (factor borra maxima producto)
open CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival (impares cuenta aumenta escala suma)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (normal numero cotas entero logaritmo)
open CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio (techo candidato lista_corta obtiene localiza cuenta_candidatos)

def encuentra (n y K : ℕ) :=
  (List.range (K+1)).any fun k=>
    (List.range (k/12+1)).any fun j=>
      let x := candidato n y k j
      decide (x<n ∧ iterar k x=y)

def examina (n D K : ℕ) :=
  (List.range (D+1)).any fun d=>encuentra n (iterar d n) K

theorem preimagen (n y K : ℕ) :
    encuentra n y K=true ↔ ∃k≤K,∃x<n,iterar k x=y := by
  simp only [encuentra,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨k,l,j,_,a,b⟩
    exact ⟨k,l,_,a,b⟩
  intro t
  obtain ⟨k,l,x,m⟩ := minimo t
  obtain ⟨j,a,rfl⟩ := mem_image.mp (localiza m)
  exact ⟨k,l,j,Nat.le_of_lt_succ (mem_range.mp a),m.1,m.2.1⟩

theorem primera (n D K : ℕ) : examina n D K=true ↔ Dentro n D K := by
  simp only [examina,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,preimagen,Dentro,Cita]

theorem esquinas (n d k : ℕ) : Esquina n d k ↔
    examina n d k=true ∧ ∀i≤d,∀j≤k,examina n i j=true → i=d ∧ j=k := by
  simp only [primera]
  exact CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.minima

end CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas
#print axioms CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas.preimagen
#print axioms CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas.primera
#print axioms CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas.esquinas
