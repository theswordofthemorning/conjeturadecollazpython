import CodexBAvocetasElPrimerPisoYLasTresAlturas

/- Codex B · R909 · Avocetas. La paridad de una columna y las traslaciones de la base y de su mitad modular obligan a que coincidan los cuatro bits. Se usa la entrada superior par. -/
namespace CodexBAvocetasUnaSolaColumnaYLaMitadPar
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

open CodexBAvocetasDosAlturasSostienenLaAnterior (dos_niveles tres_niveles cota_uno cota_tres)

open CodexBAvocetasElPrimerPisoYLasTresAlturas (corta total)

def cubre (D : ℕ) (f : Fila) :=
  corta D f ∪ (corta D f).image (fun z=>2*z%D)

theorem bajo (c : x<D) (v : x%3≠0) (a : x∉corta D f) : f x=f (D+x) := by
  by_contra b
  exact a (mem_filter.mpr ⟨ajeno.mpr ⟨by omega,v,b⟩,c⟩)

theorem misma (u : Respeta f) (e : 3∣D) (o : D%2=1) (p : x%3≠0) (c : x<D)
    (a : x∉cubre D f) :
    f x=f (D+x) ∧ (f (2*D+x)=f x ∨ f (3*D+x)=f x) := by
  have h := bajo c p (by intro t;exact a (mem_union_left _ t))
  refine ⟨h,?_⟩
  by_cases r : x%2=0
  · left
    have y : x/2∉corta D f := by
      intro t
      exact a (mem_union_right _ (mem_image.mpr ⟨_,t,by
        rw [show 2*(x/2)=x by omega,Nat.mod_eq_of_lt c]⟩))
    rw [par u (by omega : (2*D+x)%2=0),show (2*D+x)/2=D+x/2 by omega,
      ←bajo (by omega) (by omega) y,←par u r]
  right
  have y : (D+x)/2∉corta D f := by
    intro t
    exact a (mem_union_right _ (mem_image.mpr ⟨_,t,by
      rw [show 2*((D+x)/2)=D+x by omega,Nat.add_mod_left,Nat.mod_eq_of_lt c]⟩))
  rw [par u (by omega : (3*D+x)%2=0),show (3*D+x)/2=D+(D+x)/2 by omega,
    ←bajo (by omega) (by omega) y,←par u (by omega : (D+x)%2=0),←h]

theorem cuatro_iguales (u : Respeta f) (e : 3∣D) (o : D%2=1) (p : x%3≠0) (c : x<D)
    (a : x∉cubre D f) (r : cuatro f D x=false) :
    f x=f (D+x) ∧ f (D+x)=f (2*D+x) ∧ f (2*D+x)=f (3*D+x) := by
  obtain ⟨b,v⟩ := misma u e o p c a
  simp only [cuatro,fila,lee,Bool.xor_false] at r
  generalize f x=b₀, f (D+x)=b₁, f (2*D+x)=b₂, f (3*D+x)=b₃ at b v r ⊢
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all

end CodexBAvocetasUnaSolaColumnaYLaMitadPar
#print axioms CodexBAvocetasUnaSolaColumnaYLaMitadPar.bajo
#print axioms CodexBAvocetasUnaSolaColumnaYLaMitadPar.misma
#print axioms CodexBAvocetasUnaSolaColumnaYLaMitadPar.cuatro_iguales
