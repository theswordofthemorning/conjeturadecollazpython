import CodexBAvocetasMasDeCuatroQuintosDeExponente

/- Codex B · R922 · Avocetas. El test de dos alturas permite una cantidad de fallos de orden 3^(4w/5). Si se usa la incidencia externa, la misma tolerancia vale por separado en un nivel. -/
namespace CodexBAvocetasLosRelojesConToleranciaTernaria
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

open CodexBAvocetasMasDeCuatroQuintosDeExponente (cuenta siempre siempre_una)
open CodexBAvocetasElAmarreEnDosAlturasExactas (equivalencia)

def dos (K w q : ℕ) := decide ((cuenta w q)^5≤K^5*(3^w)^4)
def una (K w q : ℕ) := decide ((faltan w q).card^5≤K^5*(3^w)^4)

theorem vacio (h : nivel (3^w) q=true) : faltan w q=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x a
  obtain ⟨c,p,t⟩ := mem_filter.mp a
  have e := (lee_nivel _ _).mp h _ p (mem_range.mp c)
  exact Bool.false_ne_true (t.symm.trans e)

theorem admite (h : tablero w q=true) (K : ℕ) : dos K w q=true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  simp [dos,cuenta,vacio a,vacio b]

theorem criterio (K : ℕ) :
    Collatz ↔ ∀ H, ∃ w≥H, ∃ q, dos K w q=true := by
  constructor
  · intro g H
    obtain ⟨w,b,q,h⟩ := CodexBAvocetasElAmarreEnDosAlturasExactas.criterio.mp g H
    exact ⟨w,b,q,admite h K⟩
  intro t
  by_contra g
  obtain ⟨H,h⟩ := siempre g K
  obtain ⟨w,b,q,a⟩ := t H
  exact (h w b q).not_ge (of_decide_eq_true a)

theorem individual (C : Incidencia) (K : ℕ) :
    Collatz ↔ ∀ H, ∃ w≥H, ∃ q, una K w q=true := by
  constructor
  · intro g H
    obtain ⟨w,b,q,h⟩ := CodexBAvocetasElAmarreDeUnaSolaAltura.criterio C |>.mp g H
    exact ⟨w,b,q,by simp [una,vacio h]⟩
  intro t
  by_contra g
  obtain ⟨H,h⟩ := siempre_una C g K
  obtain ⟨w,b,q,a⟩ := t H
  exact (h w b q).not_ge (of_decide_eq_true a)

end CodexBAvocetasLosRelojesConToleranciaTernaria
#print axioms CodexBAvocetasLosRelojesConToleranciaTernaria.vacio
#print axioms CodexBAvocetasLosRelojesConToleranciaTernaria.admite
#print axioms CodexBAvocetasLosRelojesConToleranciaTernaria.criterio
#print axioms CodexBAvocetasLosRelojesConToleranciaTernaria.individual
