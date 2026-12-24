import CodexBAvocetasElPrecioDeNoCoincidir

/- Codex B · R1033 · Avocetas. Tras el cuadrado de dos W más uno pasos, todos los miembros de cualquier intervalo de peso a lo sumo W ya coinciden en peso y llegada. -/
namespace CodexBAvocetasElLimiteDeLaPrimeraCopia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLaDistanciaDeDosVecinos (Juntos Cerca unitario distancia)
open CodexBAvocetasUnaTandaComunDePares (iguala)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor conserva varios)

def limiteComun (W : ℕ) := (2*W+1)*(2*W+1)

theorem encontro (e : Cerca x y) (t : peso d x≤W) (u : peso d y≤W)
    (v : 2*3^W≤2^k) (b : (2*W+1)*k≤d) : Juntos d x y := by
  apply conserva b
  by_contra p
  have h := varios e ((menor b x).trans t) ((menor b y).trans u) v p
  have a := (menor b x).trans t
  have c := (menor b y).trans u
  omega

theorem ancho (W : ℕ) : 2*3^W≤2^(2*W+1) := by
  rw [pow_succ',pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem vecinos (t : peso d x≤W) (u : peso d (x+1)≤W)
    (b : limiteComun W≤d) : Juntos d x (x+1) :=
  encontro ⟨by omega,by omega⟩ t u (ancho W) b

theorem tramo (b : limiteComun W≤d) (f : ∀ j≤L, peso d (x+j)≤W) (t : i≤L) :
    Juntos d x (x+i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have a := ih (by omega)
    have e := vecinos (f i (by omega)) (f (i+1) t) b
    exact ⟨a.1.trans e.1,a.2.trans e.2⟩

theorem firma (b : limiteComun W≤d) (f : ∀ j≤L, peso d (x+j)≤W)
    (p : 0<x) (h : x+L<2^d) : Racha d (peso d x) (iterar d x) L := by
  refine ⟨x,p,fun j v=>?_⟩
  have a := tramo b f v
  exact ⟨by omega,a.1.symm,a.2.symm⟩

end CodexBAvocetasElLimiteDeLaPrimeraCopia
#print axioms CodexBAvocetasElLimiteDeLaPrimeraCopia.encontro
#print axioms CodexBAvocetasElLimiteDeLaPrimeraCopia.ancho
#print axioms CodexBAvocetasElLimiteDeLaPrimeraCopia.vecinos
#print axioms CodexBAvocetasElLimiteDeLaPrimeraCopia.tramo
#print axioms CodexBAvocetasElLimiteDeLaPrimeraCopia.firma
