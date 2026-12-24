import CodexBAvocetasElArbolDeUnaProgresion

/- Codex B · R989 · Avocetas. Las comparaciones exactas de h en el resto seleccionado se transforman en las aristas del árbol y viceversa. -/
namespace CodexBAvocetasLasParejasDelArbol
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaPosicionDistinta (tres)
open CodexBAvocetasLasColumnasDeUnSoloResto (residuo columna resto unico unidad cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (total unicas coloca)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ} {f g : Fila}
open CodexBAvocetasLosVerticesDelArbol (Aristas Vertices baja de_vertices misma)
open CodexBAvocetasElArbolDeUnaProgresion (arbol)
open CodexBAvocetasCuantasColumnasTieneUnResto (coloca)
open CodexBAvocetasUnaCadenaPeriodicaForzada (altura)
open CodexBAvocetasPreguntas (marca conserva si)
open CodexBAvocetasCertificado (lectura)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (encuentro)
open CodexBPendientesImpares (Cita)
open IgualdadIdentitaria (Identicos identicos_refl)
open CodexBIdentidad (shortcut)
def Coinciden (f : Fila) (a l t : ℕ) :=
  ∀ j≤t, ∀ i<2*3^j,
    h f (columna a l t j i)=h f (columna a l t j i+3^(l+t))

theorem cambia (u : Respeta f) (p : 0<x) (s : ℕ) : h f (2^s*x)=h f (3^s*x) := by
  induction s generalizing x with
  | zero => rw [pow_zero,pow_zero]
  | succ s ih =>
    rw [pow_succ 2,mul_assoc,ih (by positivity),mul_left_comm,identidad u (by positivity),
      pow_succ' 3,mul_assoc]

theorem traduce (u : Respeta f) (v : s+j=t) (p : 0<x) :
    (h f (2^s*x)=h f (2^s*(x+3^(l+j)))) ↔
    (h f (3^s*x)=h f (3^s*x+3^(l+t))) := by
  have r : 3^(l+t)=3^s*3^(l+j) := by rw [←pow_add,show l+t=s+(l+j) by omega]
  rw [cambia u p,cambia u (by positivity),mul_add (3^s),r]

theorem exacta (u : Respeta f) (v : 0<l) (p : a%3≠0) :
    Coinciden f a l t ↔ Vertices (h f) a l t := by
  rw [←arbol]
  constructor
  · intro h s j d x b r
    have q : 0<x := by
      by_contra! t
      have e : 2^s*x%3=a%3 := r.of_dvd (dvd_pow_self 3 v.ne')
      rw [show x=0 by omega,mul_zero,Nat.zero_mod] at e
      exact p e.symm
    apply (traduce u d q).mpr
    obtain ⟨k,w,i,l,g⟩ := coloca (l:=l) (k:=l+j) (t:=t) (by omega) (by omega) b r
    rw [←g]
    exact h k w i l
  intro g j b i w
  let s := t-j
  have d : s+j=t := Nat.sub_add_cancel b
  have q : 0<residuo a l s+i*3^l := by have := unidad v p s i;omega
  apply (traduce u d q).mp
  apply g s j d _
  · have r : residuo a l s<3^l := Nat.mod_lt _ (by positivity)
    have h := Nat.mul_le_mul_right (3^l) w
    rw [Nat.succ_mul,mul_assoc,←pow_add,add_comm j] at h
    omega
  exact ((show residuo a l s+i*3^l≡residuo a l s [MOD 3^l] from
    Nat.add_mul_mod_self_right _ _ _).mul_left _).trans (resto ..)

end CodexBAvocetasLasParejasDelArbol
#print axioms CodexBAvocetasLasParejasDelArbol.cambia
#print axioms CodexBAvocetasLasParejasDelArbol.traduce
#print axioms CodexBAvocetasLasParejasDelArbol.exacta
