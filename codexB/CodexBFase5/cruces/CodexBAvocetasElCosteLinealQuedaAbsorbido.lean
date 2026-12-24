import CodexBAvocetasElExcedenteSeAcumula

/- Codex B · R918 · Avocetas. Sobre potencias de tres la masa de una respuesta presente supera finalmente cualquier función lineal de la altura. Se usan dos sumaciones elementales del incremento. -/
namespace CodexBAvocetasElCosteLinealQuedaAbsorbido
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

noncomputable def M (f : Fila) (r : Bool) (w : ℕ) := reunida f r (3^w)

theorem sube (f : Fila) (r : Bool) (h : k≤n) : M f r k≤M f r n :=
  mono f r (Nat.pow_le_pow_right (by decide) h)

theorem paso (u : Respeta f) (r : Bool) (k : ℕ) :
    M f r k+M f r k/409500000≤M f r (k+1) := by
  unfold M
  rw [pow_succ]
  exact (doble_masa u r _).trans (mono f r (by omega))

theorem recta (u : Respeta f) (r : Bool) (k n : ℕ) :
    M f r k+n*(M f r k/409500000)≤M f r (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t := sube f r (by omega : k≤k+n)
    have h := paso u r (k+n)
    rw [←Nat.add_assoc,Nat.cast_succ]
    linarith

theorem supera (u : Respeta f) (p : a%3≠0) (K : ℝ) :
    ∃ j, K<M f (f a) j := by
  let k := 2*(a+1)
  have g : 0<M f (f a) k := by
    have l := Nat.lt_pow_self (by decide : 1<3) (n:=k)
    exact lt_of_lt_of_le (hay u p (by omega : a<a+1)) (mono f (f a) l.le)
  have t : 0<M f (f a) k/409500000 := by positivity
  obtain ⟨n,b⟩ := exists_nat_gt (K/(M f (f a) k/409500000))
  have r := (div_lt_iff₀ t).mp b
  refine ⟨k+n,lt_of_lt_of_le ?_ (recta u (f a) k n)⟩
  linarith

theorem lineal (u : Respeta f) (p : a%3≠0) (K : ℝ) (v : 0≤K) :
    ∃ H : ℕ, ∀ w : ℕ, H≤w → (w+1:ℝ)*K<M f (f a) w := by
  obtain ⟨k,h⟩ := supera u p (2*K*409500000)
  refine ⟨2*k+1,fun w c=>?_⟩
  let n := w-k
  have d : w+1≤2*n := by unfold n;omega
  have b : (w:ℝ)+1≤2*(n:ℝ) := by exact_mod_cast d
  have g := recta u (f a) k n
  rw [show k+n=w by unfold n;omega] at g
  have l := mul_le_mul_of_nonneg_right b v
  have z := mul_le_mul_of_nonneg_left (show 2*K≤M f (f a) k/409500000 by linarith)
    (show 0≤(n:ℝ) by positivity)
  linarith

end CodexBAvocetasElCosteLinealQuedaAbsorbido
#print axioms CodexBAvocetasElCosteLinealQuedaAbsorbido.sube
#print axioms CodexBAvocetasElCosteLinealQuedaAbsorbido.paso
#print axioms CodexBAvocetasElCosteLinealQuedaAbsorbido.recta
#print axioms CodexBAvocetasElCosteLinealQuedaAbsorbido.supera
#print axioms CodexBAvocetasElCosteLinealQuedaAbsorbido.lineal
