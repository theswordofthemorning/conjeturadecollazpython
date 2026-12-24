import CodexBAvocetasElCosteLinealQuedaAbsorbido

/- Codex B · R919 · Avocetas. Sobre [3^w,2·3^w), la potencia quinta del recuento de una respuesta supera K^5 (w+1)^5 3^(4w) para toda constante K y toda altura suficientemente grande. -/
namespace CodexBAvocetasLaCotaConCualquierConstante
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

theorem cuenta (u : Respeta f) (p : a%3≠0) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, (K*(w+1))^5*(3^w)^4<(ventana (3^w) f (f a)).card^5 := by
  obtain ⟨H,h⟩ := lineal u p ((K:ℝ)*409500000^2) (by positivity)
  refine ⟨H,fun w c=>?_⟩
  have l := CodexBAvocetasElExcedenteSeAcumula.crece u (f a) (3^w) (by positivity)
  have b : (K:ℝ)*(w+1)*escala (3^w)<(ventana (3^w) f (f a)).card := by
    apply lt_of_mul_lt_mul_right _ (by norm_num : (0:ℝ)≤409500000^2)
    calc
      _ = (w+1:ℝ)*(K*409500000^2)*escala (3^w) := by ring
      _ < M f (f a) w*escala (3^w) :=
        mul_lt_mul_of_pos_right (h w c) (pos (by positivity))
      _ ≤ _ := l
  have r := pow_lt_pow_left₀ b
    (mul_nonneg (by positivity) (no_neg _)) (by decide : 5≠0)
  rw [mul_pow,quinta] at r
  exact_mod_cast r

def acomoda (x : ℕ) := if x%3=1 then x else 2*x

theorem pone (u : Respeta f) (e : r≠f a) (c : 4*X≤D) :
    (ventana X f (f a)).card≤(otros D f r).card := by
  apply abarca (a:=acomoda)
  · intro x t
    have p := (pertenece.mp t).1
    unfold acomoda
    split <;> omega
  · intro x t
    have p := (pertenece.mp t).2.1
    unfold acomoda
    split <;> omega
  · intro x t
    have p := (pertenece.mp t).2.2
    have b : f (2*x)=f x := CodexBAvocetasReducirTodoElPeriodo.doble u 1 _
    unfold acomoda
    split <;> simp [b,p,e.symm]
  intro x t y v g
  have l := (pertenece.mp t).1
  have h := (pertenece.mp v).1
  unfold acomoda at g
  split at g <;> split at g <;> omega

theorem otras (u : Respeta f) (p : a%3≠0) (K : ℕ) :
    ∃ H : ℕ, ∀ w≥H, ∀ r, r≠f a →
      (K*(w+1))^5*(3^w)^4<(otros (3^(w+2)) f r).card^5 := by
  obtain ⟨H,h⟩ := cuenta u p K
  refine ⟨H,fun w c r e=>lt_of_lt_of_le (h w c) ?_⟩
  exact Nat.pow_le_pow_left (pone u e (by rw [pow_add];omega)) _

end CodexBAvocetasLaCotaConCualquierConstante
#print axioms CodexBAvocetasLaCotaConCualquierConstante.cuenta
#print axioms CodexBAvocetasLaCotaConCualquierConstante.pone
#print axioms CodexBAvocetasLaCotaConCualquierConstante.otras
