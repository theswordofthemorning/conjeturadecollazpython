import CodexBAvocetasInsertarPares

/- Codex B · R757 · Avocetas. Hasta el corte se conservan las paridades. Dentro de la inserción son todas pares. Desde el empalme se recupera el mismo valor en cada paso. -/
namespace CodexBAvocetasReconstruirLaCola
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuentaDeUnaFibra (base miembro primero)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasInsertarPares
open CodexBAvocetasCuatroPorImpar (ceros)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {t j i : ℕ}

theorem tramo (t i : ℕ) :
    Trazo (ancho t i) 0 (iterar t (base (inserta t i))) (iterar t (base i)) := by
  rw [(sube ..).1]
  exact ceros ..

theorem dentro {a : ℕ} (l : a<ancho t i) :
    iterar (t+a) (base (inserta t i))%2=0 := by
  have u := (tramo t i).2
  obtain ⟨b,h⟩ := Nat.exists_eq_add_of_le (show a+1≤ancho t i from l)
  rw [h,Cota.sumaPeso,Cota.sumaPeso,peso,peso] at u
  rw [Salidas.sumar]
  omega

theorem cola (l : t≤j) (i : ℕ) :
    iterar (j+ancho t i) (base (inserta t i))=iterar j (base i) ∧
    peso (j+ancho t i) (base (inserta t i))=peso j (base i) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨e,v⟩ := tramo t i
  rw [add_right_comm,Salidas.sumar,Salidas.sumar t (ancho t i),e,
    Cota.sumaPeso,Cota.sumaPeso t (ancho t i),Salidas.sumar t (ancho t i),e,v,(sube ..).2,add_zero,
    Salidas.sumar,Cota.sumaPeso]
  exact ⟨rfl,rfl⟩

theorem conserva (l : t≤j) (i w y : ℕ) :
    Trazo (j+ancho t i) w (base (inserta t i)) y ↔ Trazo j w (base i) y := by
  rw [Trazo,Trazo,(cola l i).1,(cola l i).2]

end CodexBAvocetasReconstruirLaCola
#print axioms CodexBAvocetasReconstruirLaCola.tramo
#print axioms CodexBAvocetasReconstruirLaCola.dentro
#print axioms CodexBAvocetasReconstruirLaCola.cola
#print axioms CodexBAvocetasReconstruirLaCola.conserva
