import CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso

/- Codex B · R1913 · Avocetas. Mientras los pesos empatan la distancia es menor que tres veces la inicial. Si el empate dura B pasos esa distancia es múltiplo de dos elevado a B. -/
namespace CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (mas_peso diferencia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio (saldo ordenadas cota sube gasta)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia factoriza identidad presupuesto cubierto)

theorem al_mismo_peso (h : Paralela L n (n+j)) (l : i≤L)
    (t : peso i n=peso i (n+j)) :
    iterar i n≤ iterar i (n+j) ∧
      ((iterar i (n+j):ℚ)-iterar i n)*inversa i n≤j := by
  have a := cubierto h l
  rw [potencia,t,Nat.sub_self,pow_zero,one_mul] at a
  refine ⟨by omega,?_⟩
  have b := identidad i n (n+j)
  rw [show inversa i (n+j)=inversa i n by rw [inversa,inversa,t]] at b
  push_cast at b
  linarith only [b,(cota h l).1]

theorem menos_de_tres (w : Franja α L n) (h : Paralela L n (n+j))
    (l : i≤L) (t : peso i n=peso i (n+j)) (a : 0<j) :
    iterar i (n+j)< iterar i n+3*j := by
  have b := (al_mismo_peso h l t).2
  have p : (1:ℚ)/3< inversa i n := by linarith only [w.1,(w.2.2 i l).2]
  have v : 0<(j:ℚ) := by exact_mod_cast a
  by_contra! z
  have e : (iterar i n:ℚ)+3*j≤ iterar i (n+j) := by exact_mod_cast z
  have u := mul_le_mul_of_nonneg_right e (positiva i n).le
  linarith only [u,b,mul_lt_mul_of_pos_left p v]

def Rota (L n x : ℕ) := ∀i<L,peso i n=peso i x → iterar i n≠iterar i x

theorem distintas (h : Paralela L n (n+j)) (l : i<L) (a : Rota L n (n+j))
    (t : peso i n=peso i (n+j)) : iterar i n< iterar i (n+j) :=
  ((al_mismo_peso h l.le t).1).lt_of_ne (a _ l t)

theorem por_bits (z : ∀k≤B,peso (i+k) n=peso (i+k) x) :
    iterar i n≡iterar i x [MOD 2^B] := by
  apply CodexBAvocetasUnaPalabraParaCadaListaDePesos.mismo_resto
  intro k v
  have b : peso i n=peso i x := z 0 (Nat.zero_le B)
  have p := z k v
  rw [suma,suma] at p
  omega

end CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia
#print axioms CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia.al_mismo_peso
#print axioms CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia.menos_de_tres
#print axioms CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia.distintas
#print axioms CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia.por_bits
