import CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival

/- Codex B · R1845 · Avocetas. El número de candidatos de la intersección se acota tanto por la lista de doce pasos como por una potencia menor que uno del radio. -/
namespace CodexBAvocetasElNumeroSublinealDeRivales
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

def sondeo (n y k : ℕ) :=
  if k=0 then lista_corta n y k else lista_corta n y k ∩ residuos n y k

theorem apto (m : Primero n y k x) : x∈sondeo n y k := by
  unfold sondeo
  split
  · exact localiza m
  next u => exact mem_inter.mpr ⟨localiza m,entra m (Nat.pos_of_ne_zero u)⟩

theorem cuenta (n y k : ℕ) : (sondeo n y k).card≤k/12+1 := by
  apply le_trans _ (cuenta_candidatos n y k)
  apply card_le_card
  unfold sondeo
  split
  · exact Subset.rfl
  exact inter_subset_left

theorem por_bits (a : 0<k) : (sondeo n y k).card≤sumaTotal (bits n k) := by
  rw [sondeo,ite_eq_right a.ne']
  calc
    _ ≤ (residuos n y k).card := card_le_card inter_subset_right
    _ ≤ (candidatos (bits n k)).card := card_image_le
    _ ≤ _ := by
      unfold sumaTotal
      exact single_le_sum (f:=fun j=>(candidatos j).card)
        (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))

theorem veinte (a : 0<n) (p : 0<k) :
    (sondeo n y k).card^20≤3^20*(2*max 1 (radio n k))^19 := by
  calc
    _ ≤ (sumaTotal (bits n k))^20 := Nat.pow_le_pow_left (por_bits p) _
    _ ≤ _ := potencia (raiz _)
    _ = 3^20*(2^bits n k)^19 := by rw [←pow_mul,mul_comm 19]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rango a p).2.2.2 _)

end CodexBAvocetasElNumeroSublinealDeRivales
#print axioms CodexBAvocetasElNumeroSublinealDeRivales.apto
#print axioms CodexBAvocetasElNumeroSublinealDeRivales.cuenta
#print axioms CodexBAvocetasElNumeroSublinealDeRivales.por_bits
#print axioms CodexBAvocetasElNumeroSublinealDeRivales.veinte
