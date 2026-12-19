import CifrasLetras
import CorteLey

/-!
  La criba lateral y la prueba de visita se cruzan sobre un mismo mínimo.
  Los elementos de una lista pueden tener peso cero. La ley de clases
  coincide exactamente al retirar los candidatos descartados.
-/
namespace Letras
open Raices Finset IgualdadIdentitaria CollatzLocal CollatzLocal.Descent Auditoria
open scoped Classical

def Reunidos (n x : ℕ) := ∃ m ∈ candidatos n,
  Minimo m ∧ m < 2^(19+n) ∧ Identicos x m

theorem conserva_masa (n : ℕ) : Reunidos n = Junta n := by
  funext x
  apply propext
  constructor
  · rintro ⟨m,_,hm,h,e⟩
    exact ⟨m,contiene hm h,hm,h,e⟩
  · rintro ⟨m,_,hm,h,e⟩
    exact ⟨m,necesario hm h,hm,h,e⟩

theorem piso {n : ℕ} {v : ℝ} (h : Record.Fraction (19+n) v) :
    ∃ p, v < p ∧ Ceiling.CommonDensity (Reunidos n) p := by
  rw [conserva_masa]
  exact Raices.masa h

theorem recontar (n : ℕ) (F : ℕ → Prop) :
    parcial n F = ∑ m ∈ (candidatos n).filter (fun m => F m ∧ m < 2^(19+n)), atomo m := by
  rw [parcial_ley,←finita]
  exact misma fun m hm => by
    rw [mem_filter]
    exact ⟨fun a => ⟨necesario hm a.2,a⟩,fun h => h.2⟩

def Cierre (n : ℕ) : Prop :=
  ∀ m ∈ candidatos n, 1<m → m < 2^(19+n) → Precio.Baja m

theorem misma_obligacion (n : ℕ) : Cierre n ↔ Prueba n := by
  constructor
  · intro h m _ hm he
    by_contra u
    have a := (sin_menor (by omega : 0<m)).mpr u
    exact (sin_socio a.1).mp a (h _ (necesario a he) hm he)
  · intro h m _ hm he
    by_contra u
    have a := (sin_socio (by omega : 0<m)).mpr u
    exact (sin_menor a.1).mp a (h _ (contiene a he) hm he)

theorem condicional {n : ℕ} {v : ℝ} (h : Record.Fraction (19+n) v) (c : Cierre n) :
    ∃ p, v < p ∧ Ceiling.CommonDensity LlegaA1 p :=
  alcance h ((misma_obligacion n).mp c)

theorem reducido552 : #(candidatos 533) < 2^513 ∧
    ∃ p, 999009490 / 1000000000 < p ∧ Ceiling.CommonDensity (Reunidos 533) p :=
  ⟨limite552,piso (n:=533) Capas.visita552⟩

theorem reducido565 : #(candidatos 546) < 2^525 ∧
    ∃ p, 999275591 / 1000000000 < p ∧ Ceiling.CommonDensity (Reunidos 546) p :=
  ⟨limite565,piso (n:=546) Capas.visita565⟩

theorem reducido640 : #(candidatos 621) < 2^596 ∧
    ∃ p, 999689513 / 1000000000 < p ∧ Ceiling.CommonDensity (Reunidos 621) p :=
  ⟨limite640,piso (n:=621) Capas.visita640⟩

#print axioms conserva_masa
#print axioms piso
#print axioms recontar
#print axioms misma_obligacion
#print axioms condicional
#print axioms reducido552
#print axioms reducido565
#print axioms reducido640
end Letras
