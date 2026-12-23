import CodexBArco

/- Codex B · Las potencias de dos recorren las unidades ternarias
   sin repetirse durante la primera vuelta de longitud 2·3^k. -/
namespace CodexBCicloTernario
open Finset CodexBVentanaTernaria CodexBUnaPosicion
variable {k i j c : ℕ}

theorem inyectiva (k : ℕ) :
    Set.InjOn (fun i=>2^i%3^(k+1)) ↑(range (largo k)) := by
  have h : unidades k⊆(range (largo k)).image (fun i=>2^i%3^(k+1)) := by
    intro a t
    obtain ⟨p,v⟩ := margen t
    obtain ⟨i,l,f⟩ := potencia p k
    exact mem_image.mpr ⟨i,mem_range.mpr l,Eq.trans f (Nat.mod_eq_of_lt v)⟩
  apply card_image_iff.mp
  exact le_antisymm card_image_le (by simpa only [cantidad,card_range] using card_le_card h)

theorem posicion (g : 2^i ≡ 2^j [MOD 3^(k+1)]) (l : i<largo k) : i=j%largo k :=
  inyectiva k (mem_range.mpr l) (mem_range.mpr (Nat.mod_lt j (by unfold largo;positivity)))
    (g.trans (recorta j k).symm)

theorem distingue (g : c+2^i ≡ c+2^j [MOD 3^(k+1)]) (l : i<largo k) : i=j%largo k :=
  posicion (Nat.ModEq.add_left_cancel Nat.ModEq.rfl g) l

end CodexBCicloTernario

#print axioms CodexBCicloTernario.inyectiva
#print axioms CodexBCicloTernario.distingue

