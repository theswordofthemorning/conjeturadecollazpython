import CodexBAvocetasUnaParidadImparSostienePocosCambios

/- Codex B · R907 · Avocetas. Se cuantifica el coste de recuperar la altura anterior en R882. Cada columna impar distinta de abajo se inyecta en los restos de antecedentes de las impares de arriba. -/
namespace CodexBAvocetasDosAlturasSostienenLaAnterior
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

open CodexBAvocetasElPrecioDeCambiarUnBit (dif toma dos tres triangulo tres_copias inyecta dos_potencias)

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos uno ajeno impar_D)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria abarca)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Falla)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel lee_nivel paridad)
variable {q : ℕ}

open CodexBAvocetasLosAntecedentesDeUnConjunto (proyectados cota existe)

open CodexBAvocetasLasColumnasQueNingunRelojReune (impares faltan falla testigo excluye copia tres_pisos)
open CodexBAvocetasLaReglaExactaDeUnaColumna (sitio orden valor)
open CodexBAvocetasSeguirUnaExcepcionConcreta (siguiente)
open CodexBAvocetasCuatroListasParaTresNiveles (Orden Cabe fila salto)
open CodexBAvocetasDeLasListasALosDosExtremos (Anula extremos_de_cuatro)
open CodexBAvocetasLevantarUnaColumnaMixta (posiciones)
open CodexBAvocetasDeTresNivelesAUnSalto (digito)
open CodexBAvocetasBorrarLasParejasDeIndices (lee)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open Reinicios (peso)
variable {t : Orden}

def dos_niveles (w : ℕ) (f : Fila) := impares (w+1) f ∪ impares (w+2) f
def tres_niveles (w : ℕ) (f : Fila) := impares w f ∪ dos_niveles w f

theorem llega (u : Respeta f) (p : 0<w) (h : x∈impares w f) :
    8*x%3^w∈proyectados (3^w) 5 (dos_niveles w f) := by
  obtain ⟨⟨n,y⟩,a,b,c,r,t,_,z,l,e,⟨_,_,s,i⟩,q⟩ := siguiente u ((testigo p).mp h)
  change w+1≤n at b
  change n≤w+2 at c
  change 3^w*r+z=8*x at e
  change z<3^w at l
  have g : y∈impares n f := (testigo (by omega)).mpr a
  have j : y∈dos_niveles w f := by
    rcases (show n=w+1 ∨ n=w+2 by omega) with v|v
    · rw [v] at g
      exact mem_union_left _ g
    rw [v] at g
    exact mem_union_right _ g
  have v : y=sitio w z t := congrArg Prod.snd q
  rw [v] at j
  rw [←e,Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  exact existe (n:=t.2.2) (j:=t.1) (s t i).1 j l

theorem cota_uno (u : Respeta f) (p : 0<w) :
    (impares w f).card≤63*(dos_niveles w f).card := by
  have a := copia (w:=w) (S:=impares w f) 3 (fun _ t=>(falla.mp t).1)
    (A:=proyectados (3^w) 5 (dos_niveles w f)) (fun _ t=>llega u p t)
  have c := cota (3^w) 5 (dos_niveles w f)
  omega

theorem cota_tres (u : Respeta f) (p : 0<w) :
    (tres_niveles w f).card≤64*(dos_niveles w f).card := by
  have r := cota_uno u p
  unfold tres_niveles
  have a := card_union_le (impares w f) (dos_niveles w f)
  omega

end CodexBAvocetasDosAlturasSostienenLaAnterior
#print axioms CodexBAvocetasDosAlturasSostienenLaAnterior.llega
#print axioms CodexBAvocetasDosAlturasSostienenLaAnterior.cota_uno
#print axioms CodexBAvocetasDosAlturasSostienenLaAnterior.cota_tres
