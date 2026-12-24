import CodexBAvocetasLaPosicionDeLaCopia

/- Codex B · R1050 · Avocetas. Cada período recoloca la racha y reproduce exactamente sus valores a la nueva altura. Entre ambas fechas todas las ramas de la copia nueva son pares. -/
namespace CodexBAvocetasElMismoTramoCadaVuelta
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
open CodexBAvocetasLaPosicionDeLaCopia (desplaza intermedia consecutivas)

theorem retorna (b : y<3^(w+1)) (k : ℕ) :
    2^(k*largo w)*y%3^(w+1)=y := by
  have a := ((periodo w).pow k).mul_right y
  rw [one_pow,one_mul,←pow_mul,mul_comm (largo w)] at a
  exact Eq.trans a (Nat.mod_eq_of_lt b)

theorem valor (f : Firma d i w y) (p : ℕ) :
    iterar d (numero 0 1 d i p)=y+3^w*p := by
  simp only [numero,CodexBTodasLasClasesEnCadaLinea.linea,one_mul,zero_add]
  rw [Nat.add_comm,(alzar ..).1,f.cuenta,f.valor]

theorem racha (f : ∀ j≤L, Firma d (i+j) (w+1) y) (k : ℕ) :
    ∀ j≤L, Firma (d+k*largo w) (desplaza d (w+1) y (k*largo w) i+j) (w+1) y := by
  have v := limite (f 0 (by omega))
  exact consecutivas f v (retorna v k)

theorem recorrido (f : Firma d i (w+1) y) (k p : ℕ) (l : r≤k*largo w) :
    let x := numero 0 1 (d+k*largo w) (desplaza d (w+1) y (k*largo w) i) p
    iterar (d+r) x=2^(k*largo w-r)*(y+3^(w+1)*p) ∧ peso (d+r) x=w+1 := by
  dsimp only
  have h := intermedia f (retorna (limite f) k) p
  rw [sumar,suma,h.1,h.2]
  have e := ceros r (2^(k*largo w-r)*(y+3^(w+1)*p))
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l] at e
  exact ⟨e.1,by rw [e.2,add_zero]⟩

end CodexBAvocetasElMismoTramoCadaVuelta
#print axioms CodexBAvocetasElMismoTramoCadaVuelta.retorna
#print axioms CodexBAvocetasElMismoTramoCadaVuelta.valor
#print axioms CodexBAvocetasElMismoTramoCadaVuelta.racha
#print axioms CodexBAvocetasElMismoTramoCadaVuelta.recorrido
