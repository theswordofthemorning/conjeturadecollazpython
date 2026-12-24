import CodexBAvocetasLaEleccionDeCincoBits

/- Codex B · R878 · Avocetas. Se eleva la elección finita a todas las alturas. Las órdenes del banco usan un peso ternario adicional o dos, nunca cero. -/
namespace CodexBAvocetasCincoBitsBastanParaTodaPotencia
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasBorrarLasParejasDeIndices (reduce conserva)
variable {r m N : ℕ}

open CodexBAvocetasVeinticuatroListasHaciaAtras (banco resultado)

open CodexBAvocetasLaEleccionDeCincoBits (Admitida Sirve finita potencia)
open CodexBAvocetasDecidirLaListaPorCuatroBits (resto)

theorem copia (e : k≤5) (x z D : ℕ) :
    peso k (D*x+z)=peso k (D%32*x+z%32) := by
  have h : D*x+z ≡ D%32*x+z%32 [MOD 32] :=
    ((Nat.mod_modEq D 32).symm.mul_right _).add (Nat.mod_modEq z 32).symm
  have a : 2^k∣32 := pow_dvd_pow 2 e
  rw [resto k,resto k (D%32*x+z%32),show (D*x+z)%2^k=(D%32*x+z%32)%2^k from h.of_dvd a]

theorem lleva (u : Sirve (D%32) (z%32) l) : Sirve D z l := by
  intro t n
  obtain ⟨a,b,c⟩ := u t n
  refine ⟨a,b,?_⟩
  rw [copia a]
  exact c

theorem elige (p : r<8) (e : 3^w*r+z=8*x) :
    ∃ l∈banco r, Sirve (3^w) z l := by
  have h := potencia w
  have a : 3^w*r+z ≡ 3^w%32*r+z%32 [MOD 32] :=
    ((Nat.mod_modEq _ 32).symm.mul_right _).add (Nat.mod_modEq _ 32).symm
  have t : (3^w*r+z)%8=(3^w%32*r+z%32)%8 := a.of_dvd (by decide)
  obtain ⟨l,u,v⟩ := finita (3^w%32) (by omega) (z%32) (by omega) r p (by omega) (by omega)
  exact ⟨l,u,lleva v⟩

end CodexBAvocetasCincoBitsBastanParaTodaPotencia
#print axioms CodexBAvocetasCincoBitsBastanParaTodaPotencia.copia
#print axioms CodexBAvocetasCincoBitsBastanParaTodaPotencia.lleva
#print axioms CodexBAvocetasCincoBitsBastanParaTodaPotencia.elige
