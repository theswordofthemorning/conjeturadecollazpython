import CodexBAvocetasSoloSeUsanFinitasEscalas

/- Codex B · R838 · Avocetas. Una banda finita de pesos ternarios proporciona las ecuaciones mixtas por separado en cada resto unidad de la escala inicial. -/
namespace CodexBAvocetasUnaBandaDePesosDaLasEscalas
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasColumnas (Respeta Invariantes Distingue)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBLasCuatroEscalasDelPuente (variable_grande)
open CodexBLosDosExtremosDeLaDireccion (resto coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnSaltoQueVuelveAlIntervalo
variable {r k w b c Z N M P i j : ℕ} {f : Fila}

open CodexBAvocetasElMargenDelSalto
open CodexBAvocetasUnTritoMenosDePeriodo (Periodica quita)
variable {W H A B d h : ℕ}

open CodexBAvocetasSoloSeUsanFinitasEscalas (Hasta)
open CodexBAvocetasColumnas (igual columnas)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDosRazones (pocos)
open CodexBTrazo (Trazo)
variable {n m v : ℕ} {G : Tabla}

def Banda (n m W B : ℕ) (G : Tabla) := ∀ w, W≤w → w≤W+B →
  ∀ y, y%3≠0 → y<3^w → lee n G (3^w*m) y=false

def en (W b : ℕ) (G : Tabla) : Tabla := fun j i=>G j (3^W*i+b)

theorem largo (l : 2^k*3^v≤B) : k+v≤B := by
  have t : 2^(k+v)≤2^k*3^v := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  exact (Nat.lt_two_pow_self (n:=k+v)).le.trans (t.trans l)

theorem paso (u : Invariantes G) (g : Banda n m W B G) (l : 2^k*3^v≤B)
    {x : ℕ} (z : x%3≠0) (h : x<2^k*3^(W+v)) :
    lee n G (2^k*(3^(W+v)*m)) x=false := by
  have a := interior (d:=k) (x:=x) (y:=2^k*3^(W+v)-x) (b:=3^(W+v))
    (Nat.add_sub_of_le h.le) (by omega)
  rw [←pow_add] at a
  have d := largo l
  have c := pocos k x
  rw [columnas u (show Trazo k (peso k x) x (iterar k x) from ⟨rfl,rfl⟩),←mul_assoc,←pow_add]
  exact g _ (by omega) (by omega) _ (sigue z k) a

theorem mixta (u : Invariantes G) (g : Banda n m W B G) (p : 0<W)
    (z : b%3≠0) (h : b<3^W) : Hasta n m B (en W b G) := by
  rintro s l ⟨k,v,rfl⟩ i t
  have a : (3^W*i+b)%3≠0 := by
    have : 3∣3^W*i := dvd_mul_of_dvd_left (dvd_pow_self _ p.ne') _
    omega
  have c : 3^W*i+b<2^k*3^(W+v) := by
    apply lt_of_lt_of_le (show 3^W*i+b<3^W*(i+1) by rw [Nat.mul_succ];omega)
    exact (Nat.mul_le_mul_left _ t).trans_eq (by ring)
  apply Eq.trans _ (paso u g l a c)
  apply igual
  intro j _
  rw [en]
  congr 1
  ring

end CodexBAvocetasUnaBandaDePesosDaLasEscalas
#print axioms CodexBAvocetasUnaBandaDePesosDaLasEscalas.largo
#print axioms CodexBAvocetasUnaBandaDePesosDaLasEscalas.paso
#print axioms CodexBAvocetasUnaBandaDePesosDaLasEscalas.mixta
