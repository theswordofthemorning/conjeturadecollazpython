import CodexBAvocetasElIntervaloSeActualizaConTresEnteros

/- Codex B · R1948 · Avocetas. Todo encuentro admisible impide que el lector certifique el descarte, con cualquier profundidad de exploración. Llegar al final del presupuesto de pasos no certifica nada. -/
namespace CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa visita avanza rango lee)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia grande descompone escala pesos bit)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (paso doble siguiente cuenta)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre impar_siguiente par_siguiente)

def excluye : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,q,_ => decide (q=0)
  | b+1,p,l,u,q,d =>
    if q=0 then true else if d=0 then false else
    (decide (2*p≤l) ||
      let r := paso 1 q d
      excluye b (2*p) (3*l) (3*min u (2*p)) r.1 r.2) &&
    (decide (u≤2*p) ||
      let r := paso 0 q d
      excluye b (2*p) (max l (2*p)) u r.1 r.2)

theorem cerrado (h : Paralela L n x) : distancia L n x=0 := by
  rw [distancia,potencia,h.2.1,Nat.sub_self,pow_zero,one_mul,h.1,Nat.sub_self]

theorem ninguna (h : Franja α L n) (a : Paralela L n (n+j)) (v : i≤L)
    (z : 0<p) (e : Entre p l u (relativa α i n)) (b : ℕ) :
    excluye b p l u (potencia i n (n+j)) (distancia i n (n+j))=false := by
  induction b generalizing p l u i with
  | zero =>
    have g : potencia i n (n+j)≠0 := by unfold potencia;positivity
    simp [excluye,g]
  | succ b ih =>
    have g : potencia i n (n+j)≠0 := by unfold potencia;positivity
    rw [excluye,ite_eq_right g]
    by_cases t : distancia i n (n+j)=0
    · rw [ite_eq_left t]
    rw [ite_eq_right t]
    have y : i<L := v.lt_of_ne (by rintro rfl;exact t (cerrado a))
    have w := cuenta a y
    rcases Nat.mod_two_eq_zero_or_one (iterar i n) with m|m
    · obtain ⟨c,r⟩ := par_siguiente h y e m
      rw [m] at w
      have q := ih y (by omega : 0<2*p) r
      simp only [w,decide_eq_false (not_le.mpr c),q,Bool.false_or,Bool.and_false]
    obtain ⟨c,r⟩ := impar_siguiente z h y e m
    rw [m] at w
    have q := ih y (by omega : 0<2*p) r
    simp only [w,decide_eq_false (not_le.mpr c),q,Bool.false_or,Bool.false_and]

end CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte
#print axioms CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte.cerrado
#print axioms CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte.ninguna
