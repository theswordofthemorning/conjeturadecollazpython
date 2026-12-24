import CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun

/- Codex B · R1685 · Avocetas. El orden de las pendientes se conserva en cada prefijo común. Si los dos cruzan a la vez en la cola, la rama de menor pendiente llega con el peso mínimo de la fecha anterior. -/
namespace CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (Primer Corte mirar correcto verifica primero)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (Rama Orden Faltan Empareja minimo_le bajo monotono limite_peso firmeza ultima)

theorem despeja (t : 2^d*3^v≤3^w) : minimo d+v≤w := by
  have h : v≤w := by
    have l : 3^v≤3^w := (Nat.le_mul_of_pos_left _ (by positivity)).trans t
    exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp l
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm v e,pow_add] at t
  have l := minimo_le.mpr (Nat.le_of_mul_le_mul_right t (by positivity : 0<3^v))
  omega

theorem domina (o : Orden d u k v) (j : ℕ) : minimo (d+j)+v≤u+minimo (k+j) := by
  apply despeja
  rw [pow_add,pow_add,mul_right_comm]
  have e := Nat.mul_le_mul_right (2^j) o
  rw [mul_right_comm (2^k),←pow_add,mul_comm _ (3^u)] at e
  exact e.trans (Nat.mul_le_mul_left _ (piso _))

theorem previa_sola (h : Rama k v y z) (t : Primer (k+i+1) y) :
    v+peso i z=minimo (k+i) ∧ v+peso (i+1) z=minimo (k+i) := by
  obtain ⟨a,b⟩ := (ultima h i).mp t
  have e := a i le_rfl
  have r := (siguiente (k+i)).2
  have s := partes i z
  omega

theorem condicion (a : Rama d u x z) (b : Rama k v y z) (o : Orden d u k v) :
    Empareja d k i x y ↔ Primer (k+i+1) y ∧ Faltan d u k v i := by
  constructor
  · rintro ⟨s,t⟩
    have q := (previa_sola b t).2
    have f := ((ultima a i).mp s).2
    exact ⟨t,by unfold Faltan;omega⟩
  rintro ⟨t,_,f⟩
  have q := (previa_sola b t).2
  refine ⟨(ultima a i).mpr ⟨?_,by omega⟩,t⟩
  intro j l
  have p := ((ultima b i).mp t).1 j l
  have r := domina o j
  omega

end CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto
#print axioms CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto.despeja
#print axioms CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto.domina
#print axioms CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto.previa_sola
#print axioms CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto.condicion
