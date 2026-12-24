import CodexBAvocetasLaTasaExactaDeLasTresListas

/- Codex B · R1332 · Avocetas. Un récord compara su multiplicador con el de cada visita al mismo destino hasta su fecha. -/
namespace CodexBAvocetasGanarPorLaPendiente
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

def Domina (d n : ℕ) := ∀k≤d, ∀x, iterar k x=iterar d n →
    2^d*3^peso k x≤2^k*3^peso d n

theorem gana (f : Firma d i w y) (v : pico d w y≤3^w) : Record d w y := by
  have a := (cota f le_rfl).2
  have b := (domina (u:=w) le_rfl).trans v
  have t : 2^(d-altura y w)≤1 :=
    Nat.le_of_mul_le_mul_left (show 3^w*2^(d-altura y w)≤3^w*1 by
      rw [mul_one];exact b) (by positivity)
  have h : altura y w=d := by
    by_contra! g
    have c := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤d-altura y w)
    omega
  have n := estreno_resto f le_rfl
  rw [h,Nat.mod_eq_of_lt (limite f)] at n
  exact ⟨n,v.antisymm (piso f)⟩

theorem producto (l : k≤d) :
    3^u*2^(d-k)≤3^w ↔ 2^d*3^u≤2^k*3^w := by
  have e : 2^d*3^u=2^k*(3^u*2^(d-k)) := by
    rw [mul_left_comm,←pow_add,Nat.add_sub_of_le l,mul_comm]
  rw [e]
  exact ⟨Nat.mul_le_mul_left _,fun h=>Nat.le_of_mul_le_mul_left h (by positivity)⟩

theorem nivel_bajo (f : Firma d i w y) (r : Record d w y) (l : k≤d)
    (a : iterar k x=y+3^w*b) : peso k x≤w ∧ 3^peso k x*2^(d-k)≤3^w := by
  have u : peso k x≤w := by
    by_contra! v
    exact v.ne ((tope r.1 l a v.le).2.symm)
  have g := (inversa rfl a).1
  rw [(partes u y b).1] at g
  have e := (origen f u k).mp ⟨_,g⟩
  have c := Nat.mul_le_mul_left (3^peso k x)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le_sub_left e d))
  exact ⟨u,c.trans ((domina u).trans r.2.le)⟩

end CodexBAvocetasGanarPorLaPendiente
#print axioms CodexBAvocetasGanarPorLaPendiente.gana
#print axioms CodexBAvocetasGanarPorLaPendiente.producto
#print axioms CodexBAvocetasGanarPorLaPendiente.nivel_bajo
