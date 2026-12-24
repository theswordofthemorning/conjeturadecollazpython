import CodexBAvocetasLasColumnasQueNingunRelojReune

/- Codex B · R906 · Avocetas. Con la incidencia de nueve bits, una columna de la quinta altura tiene como máximo 1023 antecedentes de longitud a lo sumo nueve. Al levantar tres pisos el factor queda en 3069. -/
namespace CodexBAvocetasUnaParidadImparSostienePocosCambios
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
open CodexBAvocetasLasDosFamiliasDeNueveBits (Incidencia Legal)
open CodexBAvocetasUnSoloNivelEnCadaOrden (dato Bien centro)
open CodexBAvocetasLasDosTraslaciones (baja resto_unidad)

theorem observa (C : Incidencia) (u : Respeta f) (b : 0<w)
    (p : x∈ajenos (3^w) f) :
    8*x%3^w∈proyectados (3^w) 9 (impares (w+5) f) := by
  obtain ⟨c,v,r⟩ := ajeno.mp p
  have a : 8*x%3^w%3≠0 := resto_unidad (by omega : (8*x)%3≠0) (dvd_pow_self _ b.ne')
  have e : 8*x%3^w<3^w := Nat.mod_lt _ (by positivity)
  by_contra n
  apply r
  apply baja C u _ b v c
  intro t h
  obtain ⟨o,l,_⟩ := dato u b a e h
  apply Bool.eq_false_iff.mpr
  intro g
  have m := falla.mpr ⟨l,o,g⟩
  exact n (existe (j:=t.1) (n:=t.2.2) h.1 m e)

theorem altura (C : Incidencia) (u : Respeta f) (b : 0<w) :
    (ajenos (3^w) f).card≤3069*(impares (w+5) f).card := by
  have a := tres_pisos (w:=w) (S:=ajenos (3^w) f) 3 (fun _ t=>(ajeno.mp t).1)
    (A:=proyectados (3^w) 9 (impares (w+5) f)) (fun _ t=>observa C u b t)
  have c := cota (3^w) 9 (impares (w+5) f)
  omega

theorem cuenta (C : Incidencia) (u : Respeta f) (w : ℕ) :
    ∃ b, (otros (3^(w+1)) f b).card≤39897*w*(impares (w+6) f).card := by
  obtain ⟨b,t⟩ := minoria u w
  have g := altura C u (by omega : 0<w+1)
  exact ⟨b,t.trans ((Nat.mul_le_mul_left _ g).trans_eq (by ring))⟩

end CodexBAvocetasUnaParidadImparSostienePocosCambios
#print axioms CodexBAvocetasUnaParidadImparSostienePocosCambios.observa
#print axioms CodexBAvocetasUnaParidadImparSostienePocosCambios.altura
#print axioms CodexBAvocetasUnaParidadImparSostienePocosCambios.cuenta
