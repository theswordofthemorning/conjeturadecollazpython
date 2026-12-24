import CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia

/- Codex B · R1914 · Avocetas. Se acota el largo hasta la primera reunión a peso igual con una expresión que sólo depende de la distancia de entrada. -/
namespace CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos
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
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (al_mismo_peso menos_de_tres Rota distintas por_bits)

theorem una (w : Franja α L n) (h : Paralela L n (n+j)) (a : Rota L n (n+j))
    (u : 0<j) (b : 3*j≤2^B) (l : i+B<L) :
    ∃k≤B,peso (i+k) n≠peso (i+k) (n+j) := by
  by_contra! z
  have t : peso i n=peso i (n+j) := z 0 (Nat.zero_le _)
  have e := distintas h (by omega : i<L) a t
  have p := menos_de_tres w h (by omega : i≤L) t u
  have g := por_bits z
  have f : 2^B∣iterar i (n+j)-iterar i n := (Nat.modEq_iff_dvd' e.le).mp g
  have := Nat.le_of_dvd (by omega : 0< iterar i (n+j)-iterar i n) f
  omega

theorem bloque (w : Franja α L n) (h : Paralela L n (n+j)) (a : Rota L n (n+j))
    (u : 0<j) (b : 3*j≤2^B) (l : i+B<L) :
    saldo i n (n+j)+2/9<saldo (i+(B+1)) n (n+j) := by
  obtain ⟨k,t,g⟩ := una w h a u b l
  have p := gasta w h (by omega : i+k<L) g
  have v := ordenadas h (by omega : i≤ i+k) (by omega)
  have q := ordenadas h (by omega : i+k+1≤ i+(B+1)) (by omega)
  linarith only [p,v,q]

theorem bloques (w : Franja α L n) (h : Paralela L n (n+j)) (a : Rota L n (n+j))
    (u : 0<j) (b : 3*j≤2^B) (l : k*(B+1)≤L) (r : 0<k) :
    (k:ℚ)*(2/9)<saldo (k*(B+1)) n (n+j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul] at l ⊢
    have p := bloque w h a u b (by omega : k*(B+1)+B<L)
    have v : (k:ℚ)*(2/9)≤saldo (k*(B+1)) n (n+j) := by
      rcases Nat.eq_zero_or_pos k with rfl|r
      · simpa using (cota h (Nat.zero_le L)).1
      exact (ih (by omega) r).le
    push_cast
    linarith only [p,v]

theorem corto (w : Franja α L n) (h : Paralela L n (n+j)) (a : Rota L n (n+j))
    (u : 0<j) (b : 3*j≤2^B) : L<18*j*(B+1) := by
  by_contra! l
  have z := bloques w h a u b l (by omega)
  push_cast at z
  linarith only [z,(cota h l).2]

end CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos
#print axioms CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.una
#print axioms CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.bloque
#print axioms CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.bloques
#print axioms CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.corto
