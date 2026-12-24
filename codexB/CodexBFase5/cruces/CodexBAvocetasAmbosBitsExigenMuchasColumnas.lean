import CodexBAvocetasLaCotaConCualquierConstante

/- Codex B · R920 · Avocetas. Si Collatz falla, la marca de 1 tiene ambos bits en las unidades. A alturas suficientes la respuesta menos frecuente supera cualquier constante por (w+1)·3^(4w/5). -/
namespace CodexBAvocetasAmbosBitsExigenMuchasColumnas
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

theorem difiere (g : ¬Collatz) : ∃ a, a%3≠0 ∧ marca 1 a≠marca 1 1 := by
  obtain ⟨⟨w,x⟩,h⟩ := CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.existe g
  by_contra! t
  have p : 0<w := h.1
  have z : CodexBAvocetasHastaElDobleDelNivel.Piso (4*3^w) (marca 1) :=
    fun i a _=>t i a
  have u := CodexBAvocetasTresNivelesYTodoElIntervalo.basta z (dvd_pow_self _ p.ne')
  exact Bool.false_ne_true ((u x h.2.1 h.2.2.1).symm.trans h.2.2.2)

theorem ambas (u : Respeta f) (p : a%3≠0) (e : f a≠f 1) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, ∀ r, (K*(w+1))^5*(3^w)^4<(otros (3^(w+2)) f r).card^5 := by
  obtain ⟨i,h⟩ := otras u p K
  obtain ⟨j,t⟩ := otras u (by decide : 1%3≠0) K
  refine ⟨max i j,fun w c r=>?_⟩
  by_cases b : r=f 1
  · exact h w (by omega) r (by rw [b];exact e.symm)
  exact t w (by omega) r b

theorem cantidad {N : ℕ → ℕ} {c : ℕ}
    (h : ∀ w, ∃ r, (otros (3^(w+2)) f r).card≤c*(w+1)*N w)
    (u : Respeta f) (p : a%3≠0) (e : f a≠f 1) (j K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, K^5*(3^(w+j))^4<(N w)^5 := by
  obtain ⟨H,t⟩ := ambas u p e (c*K*3^j)
  refine ⟨H,fun w b=>?_⟩
  obtain ⟨r,l⟩ := h w
  have g := lt_of_lt_of_le (t w b r) (Nat.pow_le_pow_left l 5)
  apply Nat.lt_of_mul_lt_mul_left (a:=(c*(w+1))^5)
  calc
    _ = (c*(w+1))^5*(K^5*(3^w)^4)*(3^j)^4 := by rw [pow_add];ring
    _ ≤ (c*(w+1))^5*(K^5*(3^w)^4)*(3^j)^5 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by positivity) (by decide))
    _ = (c*K*3^j*(w+1))^5*(3^w)^4 := by ring
    _ < _ := g
    _ = _ := by ring

end CodexBAvocetasAmbosBitsExigenMuchasColumnas
#print axioms CodexBAvocetasAmbosBitsExigenMuchasColumnas.difiere
#print axioms CodexBAvocetasAmbosBitsExigenMuchasColumnas.ambas
#print axioms CodexBAvocetasAmbosBitsExigenMuchasColumnas.cantidad
