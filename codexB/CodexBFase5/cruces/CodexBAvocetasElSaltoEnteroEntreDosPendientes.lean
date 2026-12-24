import CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor

/- Codex B · R1340 · Avocetas. Una diferencia entera en los multiplicadores supera el error si el cociente alto cubre el peso. -/
namespace CodexBAvocetasElSaltoEnteroEntreDosPendientes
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
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida abajo arriba modulo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz arbol caracteriza)
open CodexBAvocetasLaVentajaDeUnPesoMenor (pierde)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas precede no_baja copia_menor)
open CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor (corto acota)

theorem entero (a : 0<n) (b : t*D≤n) (v : D*n≤c*(n+t)) : D≤c := by
  by_contra! l
  have p := Nat.mul_le_mul_right n (show c+1≤D by omega)
  rw [Nat.add_mul,one_mul] at p
  rw [Nat.mul_add] at v
  by_cases u : t=0
  · rw [u,mul_zero] at v
    omega
  have f := (Nat.mul_lt_mul_of_pos_left l (by omega : 0<t)).trans_le b
  rw [mul_comm t] at f
  omega

theorem igual_salida (h : Vence d n) (l : d≤n) (t : k≤d)
    (v : iterar k x=iterar d n) (a : peso k x≤peso d n) :
    2^d*n≤(2^k*3^(peso d n-peso k x))*(n+peso d n) := by
  have q := Nat.mul_le_mul_left (3^peso k x) (h k t x v)
  have b := (Nat.le_add_right (3^peso k x*x) (extra k x)).trans_eq (identidad k x).symm
  rw [v] at b
  have r := Nat.mul_le_mul_left (2^d) (q.trans b)
  have e := Nat.mul_le_mul_left (2^k) (acota h l)
  rw [mul_left_comm (2^k) (2^d)] at e
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^peso k x)
  have c : 3^peso k x*3^(peso d n-peso k x)=3^peso d n := by rw [←pow_add,Nat.add_sub_of_le a]
  convert r.trans e using 1
  · ring
  calc
    _ = 2^k*((3^peso k x*3^(peso d n-peso k x))*(n+peso d n)) := by ring
    _ = _ := by rw [c]

theorem domina_peso (h : Vence d n) (p : 0<n) (l : d≤n) (b : peso d n*2^d≤n)
    (t : k≤d) (v : iterar k x=iterar d n) (a : peso k x≤peso d n) :
    2^d*3^peso k x≤2^k*3^peso d n := by
  have g := entero p b (igual_salida h l t v a)
  have r := Nat.mul_le_mul_right (3^peso k x) g
  rwa [mul_assoc,←pow_add,Nat.sub_add_cancel a] at r

end CodexBAvocetasElSaltoEnteroEntreDosPendientes
#print axioms CodexBAvocetasElSaltoEnteroEntreDosPendientes.entero
#print axioms CodexBAvocetasElSaltoEnteroEntreDosPendientes.igual_salida
#print axioms CodexBAvocetasElSaltoEnteroEntreDosPendientes.domina_peso
