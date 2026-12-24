import CodexBAvocetasCuatroListasParaTresNiveles

/- Codex B · R866 · Avocetas. Los k pasos solicitados nunca exceden cuatro. Sus pesos dependen sólo del residuo módulo dieciséis. Esto eleva la verificación local a todo D impar y todo z. -/
namespace CodexBAvocetasDecidirLaListaPorCuatroBits
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

theorem resto (k x : ℕ) : peso k x=peso k (x%2^k) := by
  have h := (alzar k (x%2^k) (x/2^k)).2
  rwa [Nat.mod_add_div] at h

theorem misma (e : k≤4) (x z D : ℕ) :
    peso k (D*x+z)=peso k (D%16*x+z%16) := by
  have h : D*x+z ≡ D%16*x+z%16 [MOD 16] :=
    ((Nat.mod_modEq D 16).symm.mul_right _).add (Nat.mod_modEq z 16).symm
  have a : 2^k∣16 := pow_dvd_pow 2 e
  rw [resto k,resto k (D%16*x+z%16),show (D*x+z)%2^k=(D%16*x+z%16)%2^k from h.of_dvd a]

theorem traslada (h : Util (D%16) (z%16) l) : Util D z l := by
  intro t b
  obtain ⟨p,q,r⟩ := h t b
  exact ⟨p,q,by rw [misma p];exact r⟩

theorem elige (p : D%2=1) (z : ℕ) : Eleccion D z := by
  have h := ((restos (D%16) (by omega)).resolve_left (by omega)) (z%16) (by omega)
  constructor
  · exact fun a=>traslada (h.1 (by omega))
  intro a
  rcases h.2 (by omega) with b|b|b
  · exact Or.inl (traslada b)
  · exact Or.inr (Or.inl (traslada b))
  exact Or.inr (Or.inr (traslada b))

end CodexBAvocetasDecidirLaListaPorCuatroBits
#print axioms CodexBAvocetasDecidirLaListaPorCuatroBits.resto
#print axioms CodexBAvocetasDecidirLaListaPorCuatroBits.misma
#print axioms CodexBAvocetasDecidirLaListaPorCuatroBits.traslada
#print axioms CodexBAvocetasDecidirLaListaPorCuatroBits.elige
