import CodexBAvocetasLosRelojesDeLasDosFases

/- Codex B · R1096 · Avocetas. Desde una llegada máxima, añadir n unos binarios al índice hace que cada rama siga la última columna desde su fecha W. -/
namespace CodexBAvocetasLaColaDeImparesEnCadaCopia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasLosImparesDelBorde (fila mas parte final)
open CodexBAvocetasNoVolverAlTramoImpar (salto)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (extremo finito repite)
open CodexBAvocetasOchoPasosYPesoSinCota (Primero primer_ocho primer_nueve)
open CodexBAvocetasLosRelojesDeLasDosFases (Relojes ocho_relojes nueve_relojes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u w x y z H W L U V N : ℕ} {v : Cuatro}

def sube (H n i : ℕ) := i+2^H*(2^n-1)
def Cola (H W n : ℕ) (v : Cuatro) :=
  ∀p, iterar H (v p)=iterar W (fila (2^(W+n)) p)

theorem dentro (b : i<2^H) (n : ℕ) : sube H n i<2^(H+n) := by
  have l : 0<2^n := by positivity
  unfold sube
  rw [pow_add,Nat.mul_sub,mul_one]
  have g := Nat.mul_le_mul_left (2^H) (show 1≤2^n from l)
  rw [mul_one] at g
  omega

theorem direccion (H n i p : ℕ) :
    numero 0 1 (H+n) (sube H n i) p=i+2^H*(fila (2^n) p) := by
  simp only [numero,CodexBTodasLasClasesEnCadaLinea.linea,one_mul,zero_add,sube,pow_add]
  have e : fila (2^n) p=2^n-1+2^n*p := by
    have a : 0<2^n := by positivity
    unfold fila
    rw [mul_add,mul_one]
    omega
  rw [e]
  ring

theorem imita (g : Firma H i W (3^W-1)) (n : ℕ) :
    Cola H W n (numero 0 1 (H+n) (sube H n i)) := by
  intro p
  suffices iterar H (numero 0 1 (H+n) (sube H n i) p)+1=
      iterar W (fila (2^(W+n)) p)+1 from Nat.add_right_cancel this
  rw [direccion,(alzar ..).1,g.cuenta,g.valor,parte (by omega),
    show W+n-W=n by omega]
  have a : 0<3^W := by positivity
  have e := congrArg (fun u=>3^W*u) (mas (by positivity : 0<2^n) p)
  rw [mul_add,mul_one] at e
  omega

theorem sigue (g : Cola H W n v) (p j : ℕ) :
    iterar (H+j) (v p)=iterar (W+j) (fila (2^(W+n)) p) := by rw [sumar,sumar,g p]

theorem llegada (g : Cola H W n v) (p : ℕ) :
    iterar (H+n) (v p)=fila (3^(W+n)) p :=
  (sigue g p n).trans (final ..)

end CodexBAvocetasLaColaDeImparesEnCadaCopia
#print axioms CodexBAvocetasLaColaDeImparesEnCadaCopia.dentro
#print axioms CodexBAvocetasLaColaDeImparesEnCadaCopia.direccion
#print axioms CodexBAvocetasLaColaDeImparesEnCadaCopia.imita
#print axioms CodexBAvocetasLaColaDeImparesEnCadaCopia.sigue
#print axioms CodexBAvocetasLaColaDeImparesEnCadaCopia.llegada
