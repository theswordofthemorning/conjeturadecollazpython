import CodexBAvocetasUnaComparacionPorUnidad

/- Codex B · R1049 · Avocetas. El cociente euclidiano del nuevo objetivo por tres elevado al peso sitúa la copia de todo el tramo, con un mismo desplazamiento para todos los prefijos. -/
namespace CodexBAvocetasLaPosicionDeLaCopia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes propaga minimo techo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasLaPrimeraRacha (positiva cotas)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira multiplica)
open CodexBAvocetasLaTablaDeLasAusencias (coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBVentanaTernaria (largo periodo)
open CodexBAvocetasPreguntas (numero)
variable {p q : ℕ}

def desplaza (d w z n i : ℕ) := i+2^d*(2^n*z/3^w)

theorem bajo (l : i<2^d) (b : z<3^w) :
    desplaza d w z n i<2^(d+n) := by
  have p : 2^n*z/3^w<2^n :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (Nat.mul_lt_mul_of_pos_left b (by positivity))
  have t := Nat.mul_le_mul_left (2^d) (show 2^n*z/3^w+1≤2^n by omega)
  unfold desplaza
  rw [pow_add]
  rw [Nat.mul_succ] at t
  omega

theorem intermedia (f : Firma d i w y) (r : 2^n*z%3^w=y) (p : ℕ) :
    iterar d (numero 0 1 (d+n) (desplaza d w z n i) p)=2^n*(z+3^w*p) ∧
    peso d (numero 0 1 (d+n) (desplaza d w z n i) p)=w := by
  have a : numero 0 1 (d+n) (desplaza d w z n i) p=
      i+2^d*(2^n*z/3^w+2^n*p) := by
    unfold numero CodexBTodasLasClasesEnCadaLinea.linea desplaza
    rw [pow_add]
    ring
  rw [a,(alzar ..).1,(alzar ..).2,f.cuenta,f.valor]
  rw [←r,mul_add,←add_assoc,Nat.mod_add_div,mul_add,mul_left_comm (3^w)]
  exact ⟨rfl,rfl⟩

theorem copia (f : Firma d i w y) (b : z<3^w) (r : 2^n*z%3^w=y) :
    Firma (d+n) (desplaza d w z n i) w z := by
  have h := intermedia f r 0
  simp only [numero,CodexBTodasLasClasesEnCadaLinea.linea,mul_zero,zero_add,one_mul,add_zero] at h
  refine ⟨bajo f.bajo b,?_,?_⟩
  · rw [suma,h.1,h.2,(ceros n z).2,add_zero]
  rw [sumar,h.1,(ceros n z).1]

theorem consecutivas (f : ∀ j≤L, Firma d (i+j) w y) (b : z<3^w) (r : 2^n*z%3^w=y) :
    ∀ j≤L, Firma (d+n) (desplaza d w z n i+j) w z := by
  intro j l
  rw [show desplaza d w z n i+j=desplaza d w z n (i+j) by unfold desplaza;omega]
  exact copia (f j l) b r

end CodexBAvocetasLaPosicionDeLaCopia
#print axioms CodexBAvocetasLaPosicionDeLaCopia.bajo
#print axioms CodexBAvocetasLaPosicionDeLaCopia.intermedia
#print axioms CodexBAvocetasLaPosicionDeLaCopia.copia
#print axioms CodexBAvocetasLaPosicionDeLaCopia.consecutivas
