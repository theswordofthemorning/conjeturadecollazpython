import CodexBAvocetasElPrecioDeCadaPesoMenor

/- Codex B · R1268 · Avocetas. Para decidir la entrada interior de la rama positiva se reúnen los precios en un único máximo entero, común a todas las ramas. -/
namespace CodexBAvocetasElMaximoDeLasAlturasTernarias
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Interior Libera Pendiente Reducida)
open CodexBAvocetasLaBajadaEsUnAntecesor (solo_firma)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide)
open CodexBAvocetasTodosLosPesosDelSufijo (recorta menor)
open CodexBAvocetasElPesoDeUnAntecesorInterior (corto tope)
open CodexBAvocetasUnaPruebaParaCadaPeso (Visita Cabe caracteriza)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes grande corte abajo)
open CodexBAvocetasSoloHaceFaltaLaUltimaRama (visita pendiente ultima)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura identifica origen inicio recorta_resto crece)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cero cota producto precio)
open Finset (range mem_range)

noncomputable def nivel (d y u : ℕ) := 3^u*2^(d-altura y u)

noncomputable def pico (d w y : ℕ) := (range (w+1)).sup (nivel d y)

theorem domina (l : u≤w) : nivel d y u≤pico d w y :=
  Finset.le_sup (f:=nivel d y) (mem_range.mpr (by omega : u<w+1))

theorem umbral (d w y z : ℕ) : pico d w y≤z ↔ ∀u≤w, nivel d y u≤z := by
  refine ⟨fun h _ l=>(domina l).trans h,fun f=>Finset.sup_le fun u g=>f _ ?_⟩
  exact Nat.le_of_lt_succ (mem_range.mp g)

theorem alcanza (d w y : ℕ) : ∃u≤w, pico d w y=nivel d y u := by
  obtain ⟨u,l,b⟩ := Finset.exists_mem_eq_sup (range (w+1))
    (show (range (w+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) (nivel d y)
  exact ⟨u,Nat.le_of_lt_succ (mem_range.mp l),b⟩

theorem extremos (r : Nueva d w y) :
    nivel d y 0=2^d ∧ nivel d y w=3^w := by
  simp only [nivel,cero,inicio r,Nat.sub_zero,Nat.sub_self,pow_zero,mul_one,one_mul]
  trivial

theorem debajo (f : Firma d i w y) (l : u≤w) (p : 0<b) :
    Visita d (y+3^w*b) u ↔ y+3^w*b<nivel d y u := by
  rw [caracteriza (grande l p y) (show Origen u ((y+3^w*b)%3^u) (altura y u) by
    rw [(partes l y b).1];exact origen f l),Cabe,nivel,
    Nat.div_lt_iff_lt_mul (by positivity : 0<3^u),mul_comm (2^_) (3^u)]

end CodexBAvocetasElMaximoDeLasAlturasTernarias
#print axioms CodexBAvocetasElMaximoDeLasAlturasTernarias.domina
#print axioms CodexBAvocetasElMaximoDeLasAlturasTernarias.umbral
#print axioms CodexBAvocetasElMaximoDeLasAlturasTernarias.alcanza
#print axioms CodexBAvocetasElMaximoDeLasAlturasTernarias.extremos
#print axioms CodexBAvocetasElMaximoDeLasAlturasTernarias.debajo
