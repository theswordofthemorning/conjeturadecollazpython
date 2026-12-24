import CodexBAvocetasAmbosBitsExigenMuchasColumnas

/- Codex B · R921 · Avocetas. En dos alturas consecutivas, sin hipótesis externas, la cantidad de posiciones impares distintas supera finalmente cualquier múltiplo fijo de 3^(4w/5). Con la incidencia de nueve bits vale en cada altura. -/
namespace CodexBAvocetasMasDeCuatroQuintosDeExponente
open Finset
open Salidas (iterar T)
open CodexBAvocetasLosPesosDelBordeExterior (paquetes digito masa hijo impar Valida todas coeficientes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso paquetes
variable {x y z n X D w a b : ℕ}

open CodexBAvocetasLasDesigualdadesDeCadaUnidad (valida maximo regresa doble impar_cota)

open CodexBAvocetasElExponenteCuatroQuintos (escala aporte extra no_neg pos quinta crece positivo holgura)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
variable {f : Fila} {r : Bool}

open CodexBAvocetasLaMasaDeUnaRespuesta (color limpia no_negativo uno_mas)

open CodexBAvocetasDosRamasSinDobleCuenta (borde)

open CodexBAvocetasCuatroQuintosEnCadaIntervalo (ventana pertenece alto)

open CodexBAvocetasElExcedenteSeAcumula (reunida mono doble_masa hay)
variable {k m : ℕ}

open CodexBAvocetasElCosteLinealQuedaAbsorbido (M lineal)
open CodexBAvocetasLaRespuestaMinoritaria (otros abarca)
variable {K H : ℕ}

open CodexBAvocetasLaCotaConCualquierConstante (otras)
open CodexBAvocetasPreguntas (marca conserva)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLasColumnasQueNingunRelojReune (impares faltan excluye)
open CodexBAvocetasDosAlturasSostienenLaAnterior (dos_niveles)
open CodexBAvocetasLasDosFamiliasDeNueveBits (Incidencia)

open CodexBAvocetasAmbosBitsExigenMuchasColumnas (difiere cantidad)
open CodexBAvocetasElTableroTernarioConRelojes (nivel tablero ramas lee_nivel)
variable {q j : ℕ}

theorem desplaza {N : ℕ → ℕ}
    (h : ∃ H : ℕ, ∀ w≥H, K^5*(3^(w+j))^4<(N (w+j))^5) :
    ∃ H : ℕ, ∀ w≥H, K^5*(3^w)^4<(N w)^5 := by
  obtain ⟨H,t⟩ := h
  refine ⟨H+j,fun w b=>?_⟩
  have a := t (w-j) (by omega)
  rwa [Nat.sub_add_cancel (by omega : j≤w)] at a

theorem dos (u : Respeta f) (p : a%3≠0) (e : f a≠f 1) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, K^5*(3^w)^4<(dos_niveles w f).card^5 := by
  apply desplaza (j:=2) (N:=fun w=>(dos_niveles w f).card)
  exact cantidad (c:=157209) (N:=fun w=>(dos_niveles (w+2) f).card)
    (fun w=>CodexBAvocetasCuantosCambiosExplicanDosAlturas.cuenta u (w+1)) u p e 2 K

theorem una (C : Incidencia) (u : Respeta f) (p : a%3≠0) (e : f a≠f 1) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, K^5*(3^w)^4<(impares w f).card^5 := by
  apply desplaza (j:=7) (N:=fun w=>(impares w f).card)
  exact cantidad (c:=39897) (N:=fun w=>(impares (w+7) f).card)
    (fun w=>CodexBAvocetasUnaParidadImparSostienePocosCambios.cuenta C u (w+1)) u p e 7 K

def cuenta (w q : ℕ) := (faltan (w+1) q).card+(faltan (w+2) q).card

theorem siempre (g : ¬Collatz) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, ∀ q, K^5*(3^w)^4<(cuenta w q)^5 := by
  obtain ⟨a,p,e⟩ := difiere g
  obtain ⟨H,t⟩ := dos (conserva 1) p e K
  refine ⟨H,fun w b q=>lt_of_lt_of_le (t w b) (Nat.pow_le_pow_left ?_ 5)⟩
  exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card (excluye (conserva 1) _ q))
    (card_le_card (excluye (conserva 1) _ q)))

theorem siempre_una (C : Incidencia) (g : ¬Collatz) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, ∀ q, K^5*(3^w)^4<(faltan w q).card^5 := by
  obtain ⟨a,p,e⟩ := difiere g
  obtain ⟨H,t⟩ := una C (conserva 1) p e K
  exact ⟨H,fun w b q=>lt_of_lt_of_le (t w b) (Nat.pow_le_pow_left
    (card_le_card (excluye (conserva 1) w q)) 5)⟩

end CodexBAvocetasMasDeCuatroQuintosDeExponente
#print axioms CodexBAvocetasMasDeCuatroQuintosDeExponente.desplaza
#print axioms CodexBAvocetasMasDeCuatroQuintosDeExponente.dos
#print axioms CodexBAvocetasMasDeCuatroQuintosDeExponente.una
#print axioms CodexBAvocetasMasDeCuatroQuintosDeExponente.siempre
#print axioms CodexBAvocetasMasDeCuatroQuintosDeExponente.siempre_una
