import CodexBAvocetasUnaSolaColumnaYLaMitadPar

/- Codex B · R910 · Avocetas. Sin ninguna hipótesis de incidencia externa, las paridades impares de dos alturas acotan la respuesta minoritaria del piso de abajo. -/
namespace CodexBAvocetasCuantosCambiosExplicanDosAlturas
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

open CodexBAvocetasUnaSolaColumnaYLaMitadPar (cubre cuatro_iguales)

theorem resto (u : Respeta f) (p : 0<w) (a : x∈ajenos (3^w) f) :
    x%3^w∈cubre (3^w) f ∪ impares w f := by
  obtain ⟨l,q,h⟩ := ajeno.mp a
  have d : 3∣3^w := dvd_pow_self _ p.ne'
  have t : x%3^w%3≠0 := by rwa [Nat.mod_mod_of_dvd _ d]
  have v := Nat.mod_lt x (by positivity : 0<3^w)
  by_contra n
  apply h
  have b : x%3^w∉cubre (3^w) f := fun b=>n (mem_union_left _ b)
  have e : cuatro f (3^w) (x%3^w)=false := Bool.eq_false_iff.mpr
    (fun e=>n (mem_union_right _ (falla.mpr ⟨v,t,e⟩)))
  obtain ⟨r,s,g⟩ := cuatro_iguales u d (impar_D _) t v b e
  have c := Nat.div_add_mod x (3^w)
  have m : x/3^w<3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr l
  have g₀ := Nat.zero_le (x/3^w)
  rcases (show x/3^w=0 ∨ x/3^w=1 ∨ x/3^w=2 by omega) with j|j|j
  · rw [j,mul_zero,zero_add] at c
    rwa [c] at r
  · rw [j,mul_one] at c
    rw [←c,show 3^w+(3^w+x%3^w)=2*3^w+x%3^w by ring]
    exact s
  rw [j,mul_comm (3^w) 2] at c
  rw [←c,show 3^w+(2*3^w+x%3^w)=3*3^w+x%3^w by ring]
  exact g

theorem total_dos (u : Respeta f) (p : 0<w) :
    (ajenos (3^w) f).card≤12093*(dos_niveles w f).card := by
  have a := tres_pisos (w:=w) (S:=ajenos (3^w) f) 0 (fun _ t=>(ajeno.mp t).1)
    (A:=cubre (3^w) f∪impares w f) (fun _ t=>by simpa using resto u p t)
  have b : (cubre (3^w) f).card≤(corta (3^w) f).card+(corta (3^w) f).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have c := card_union_le (cubre (3^w) f) (impares w f)
  have l := total u p
  have r := cota_uno u p
  omega

theorem cuenta (u : Respeta f) (w : ℕ) :
    ∃ b, (otros (3^(w+1)) f b).card≤157209*w*(dos_niveles (w+1) f).card := by
  obtain ⟨b,t⟩ := minoria u w
  have g := total_dos u (by omega : 0<w+1)
  exact ⟨b,t.trans ((Nat.mul_le_mul_left _ g).trans_eq (by ring))⟩

end CodexBAvocetasCuantosCambiosExplicanDosAlturas
#print axioms CodexBAvocetasCuantosCambiosExplicanDosAlturas.resto
#print axioms CodexBAvocetasCuantosCambiosExplicanDosAlturas.total_dos
#print axioms CodexBAvocetasCuantosCambiosExplicanDosAlturas.cuenta
