import CodexBAvocetasLaEscalaDeLaColumnaRota

/- Codex B · R996 · Avocetas. El fallo que explica un cambio pertenece a la lista del prefijo elegido. Se usa la cota estricta en la última columna de los dos pisos. -/
namespace CodexBAvocetasSoloFallosDelMismoResto
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnIntervaloDesdeUnResiduo (bajo unidad representa intervalo)
open CodexBAvocetasElAmarreHastaVeinteVecesD (veinte)
open CodexBAvocetasUnTestEnUnSoloResto (pasa)
open CodexBAvocetasLasColumnasDeUnSoloResto (columna cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (orden coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno)
open CodexBAvocetasLasComparacionesRotas (rotas rota)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
open Finset
open CodexBAvocetasDeUnCambioALaLista (cota sigue toca)
open CodexBAvocetasLaEscalaDeLaColumnaRota (Huella unica quita localiza)
def lista (a l t : ℕ) :=
  (range (t+1)).biUnion fun j=>(range (2*3^j)).image (columna a l t j)

def malas (f : Fila) (a l t : ℕ) :=
  (lista a l t).filter fun z=>h f z≠h f (z+3^(l+t))

theorem miembro : z∈lista a l t ↔ ∃ j≤t, ∃ i<2*3^j, columna a l t j i=z := by
  simp only [lista,mem_biUnion,mem_range,mem_image,Nat.lt_succ_iff]

theorem dentro (u : Respeta f) (m : z∈rotas (3^(n+d)) f) (v : l≤n)
    (p : i≤d) (b : z=3^i*x) (g : 2^i*x≡a [MOD 3^l]) :
    z∈malas f a l (n+d-l) := by
  obtain ⟨r,s,t⟩ := rota.mp m
  have e := CodexBAvocetasLaFraccionDeUnaExcepcion.borde u (w:=n+d) (x:=z) ⟨r,s,t⟩
  have w : i+(n+d-i)=l+(n+d-l) := by omega
  have l₁ : x<2*3^(n+d-i) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^i)
    rw [←b,mul_left_comm,←pow_add,Nat.add_sub_of_le (by omega : i≤n+d)]
    exact e
  refine mem_filter.mpr ⟨miembro.mpr ?_,?_⟩
  · rw [b]
    exact coloca (by omega) w l₁ g
  rwa [Nat.add_sub_of_le (by omega : l≤n+d)]

theorem sitia (u : Respeta f) (p : a%3≠0) (g : 0<l) (v : l≤n)
    (m : 2^(6*3^l)≤3^d) (b : x∈ajenos (3^(n+2)) f) :
    ∃ e r z, Codigo a l x e r ∧ z∈malas f a l (n+d-l) ∧ Huella n z r := by
  obtain ⟨e,r,y,q,h,i,t,z,a₁,l₁⟩ := toca u (by omega : 0<a) v m b
  obtain ⟨c,j,_,f',k⟩ := localiza t v g p q h l₁
  exact ⟨e,r,z,q,dentro u a₁ v t j f',k⟩

end CodexBAvocetasSoloFallosDelMismoResto
#print axioms CodexBAvocetasSoloFallosDelMismoResto.miembro
#print axioms CodexBAvocetasSoloFallosDelMismoResto.dentro
#print axioms CodexBAvocetasSoloFallosDelMismoResto.sitia
