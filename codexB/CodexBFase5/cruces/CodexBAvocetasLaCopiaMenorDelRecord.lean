import CodexBAvocetasTodoPrefijoDeUnRecord

/- Codex B · R1335 · Avocetas. Los mínimos para fecha, peso y destino comunes se recuperan con los bits bajos. -/
namespace CodexBAvocetasLaCopiaMenorDelRecord
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva estreno)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide corta)
open CodexBAvocetasElPesoDeUnAntecesorInterior (tope)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (estreno_resto)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (piso)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto nivel_bajo)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (favorece obliga criterio principal baja_indice)
open CodexBAvocetasTodoPrefijoDeUnRecord (antes prefijo firme)

def Menor (d n : ℕ) := ∀x, peso d x=peso d n → iterar d x=iterar d n → n≤x

def Elegida (d n : ℕ) := Domina d n ∧ Menor d n

theorem abajo (h : Menor d (i+2^d*b)) : Menor d i := by
  intro x t v
  have a := h (x+2^d*b) (by rw [(alzar ..).2,(alzar d i ..).2,t])
    (by rw [(alzar ..).1,(alzar d i ..).1,v,t])
  omega

theorem arriba (h : Menor d i) (a : i<2^d) (b : ℕ) : Menor d (i+2^d*b) := by
  intro x t v
  have l := divide d x
  have r := divide d (i+2^d*b)
  rw [v,t] at l
  have g := l.1.symm.trans r.1
  have m := l.2.symm.trans r.2
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a] at g
  rw [Nat.add_mul_div_left _ _ (by positivity : 0<2^d),Nat.div_eq_of_lt a,zero_add] at m
  have u := (corta d x).cuenta.trans t
  rw [(alzar ..).2] at u
  have c := Nat.add_le_add_right (h _ u g) (2^d*b)
  rw [←m,Nat.mod_add_div,m] at c
  exact c

theorem modulo (d n : ℕ) : Menor d n ↔ Menor d (n%2^d) := by
  have a : Menor d (n%2^d+2^d*(n/2^d)) ↔ Menor d (n%2^d) :=
    ⟨abajo,fun h=>arriba h (Nat.mod_lt _ (by positivity)) _⟩
  rwa [Nat.mod_add_div] at a

theorem test (d n : ℕ) : Elegida d n ↔ Elegida d (n%2^d) :=
  and_congr (baja_indice ..) (modulo ..)

end CodexBAvocetasLaCopiaMenorDelRecord
#print axioms CodexBAvocetasLaCopiaMenorDelRecord.abajo
#print axioms CodexBAvocetasLaCopiaMenorDelRecord.arriba
#print axioms CodexBAvocetasLaCopiaMenorDelRecord.modulo
#print axioms CodexBAvocetasLaCopiaMenorDelRecord.test
