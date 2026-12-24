import CodexBAvocetasDeTresNivelesAUnSalto

/- Codex B · R870 · Avocetas. Al reducir módulo D después de cada duplicación sólo se necesita el salto desde posiciones menores que D. El giro recorre todas las unidades. -/
namespace CodexBAvocetasElGiroRecuperaCadaUnidad
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasDecidirLaListaPorCuatroBits (elige)

open CodexBAvocetasDeLasListasALosDosExtremos (Anula extremos_de_cuatro)
open CodexBAvocetasColumnas (Respeta Invariantes columnas)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)

open CodexBAvocetasLevantarUnaColumnaMixta (cuatro Tres posiciones mezcla)
open CodexBAvocetasReducirTodoElPeriodo (doble)

open CodexBAvocetasDeTresNivelesAUnSalto (Salto recupera)
open CodexBAvocetasCuatroPorImpar (unidad)

theorem gira (u : Respeta f) (h : Salto D f) (e : 3∣D) (p : x%3≠0) (c : x<D) :
    f (2*x%D)=f x := by
  by_cases l : 2*x<D
  · rw [Nat.mod_eq_of_lt l]
    exact doble u 1 x
  have z : 2*x-D<D := by omega
  have a := h (2*x-D) (by omega) z
  rw [Nat.add_sub_of_le (by omega : D≤2*x)] at a
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt z,a]
  exact doble u 1 x

theorem orbita (u : Respeta f) (h : Salto D f) (e : 3∣D) (c : 1<D) (i : ℕ) :
    f (2^i%D)=f 1 := by
  induction i with
  | zero => rw [pow_zero,Nat.mod_eq_of_lt c]
  | succ i ih =>
    have a : (2^i%D)%3≠0 := by
      rw [Nat.mod_mod_of_dvd _ e]
      simpa using unidad (by decide : 1%3≠0) i
    rw [pow_succ',←Nat.mul_mod_mod,gira u h e a (Nat.mod_lt _ (by omega)),ih]

theorem todas (u : Respeta f) (h : Salto (3^w) f) (b : 0<w)
    (p : x%3≠0) (c : x<3^w) : f x=f 1 := by
  have l : 1<3^w := by omega
  obtain ⟨i,v,_,a⟩ := CodexBPasoTernario.ajusta p (by decide : 1%3≠0) 0 w
  have t := orbita u h (dvd_pow_self _ b.ne') l i
  rw [mul_one] at a
  rwa [a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c] at t

end CodexBAvocetasElGiroRecuperaCadaUnidad
#print axioms CodexBAvocetasElGiroRecuperaCadaUnidad.gira
#print axioms CodexBAvocetasElGiroRecuperaCadaUnidad.orbita
#print axioms CodexBAvocetasElGiroRecuperaCadaUnidad.todas
