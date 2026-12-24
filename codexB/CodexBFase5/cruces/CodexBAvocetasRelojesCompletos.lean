import CodexBAvocetasTodasLasTempranas

/- Codex B · R710 · Avocetas. Todos los k y todos los relojes desde cero hasta d más cinco. La fracción de columnas que dan alguna reunión decrece al menos exponencialmente salvo un factor lineal. -/
namespace CodexBAvocetasRelojesCompletos
open Finset
open CodexBAvocetasLibreEnEscalaFinita (Alguna clasifica)
open CodexBAvocetasTodasLasTempranas (iniciales dos escalas todas suma)
open CodexBAvocetasColumnasVisibles (vistas)
open CodexBAvocetasDosExponenciales (cota)
open CodexBAvocetasCuantasColumnasPorEntrada (reescala)
open scoped Classical

noncomputable def aciertos (d : ℕ) := (range (2^d)).filter (Alguna d)

theorem union (d : ℕ) : aciertos d=vistas d ∪ todas d := by
  ext i
  simp only [aciertos,vistas,todas,escalas,dos,iniciales,mem_filter,mem_range,
    mem_union,mem_biUnion,Nat.lt_succ_iff]
  by_cases l : i<2^d
  · rw [clasifica l]
    simp only [l,true_and,←exists_and_left,Nat.lt_succ_iff]
  simp [l]

theorem total (d : ℕ) :
    16^(d+5)*(aciertos d).card≤(64*(d+7)+8)*31^(d+5) := by
  have b := reescala (x:=(vistas d).card) (y:=8) (a:=25) (b:=34) (n:=d)
    (by rw [mul_comm (34^d)];exact cota d) (by decide : 16*34≤25*31) (by decide)
  have v : 16^(d+5)*(vistas d).card≤8*31^(d+5) := by
    rw [pow_add,pow_add,mul_right_comm]
    exact (Nat.mul_le_mul b (show (16:ℕ)^5≤31^5 by decide)).trans (le_of_eq (by ring))
  rw [union,add_mul,add_comm (64*(d+7)*31^(d+5))]
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le ..))
  rw [mul_add]
  exact Nat.add_le_add v (suma d)

theorem cota_final (d : ℕ) :
    16^d*(aciertos d).card≤2048*(d+8)*31^d := by
  have f := total d
  rw [pow_add,pow_add,mul_right_comm,←mul_assoc (64*(d+7)+8),mul_right_comm (64*(d+7)+8)] at f
  apply Nat.le_of_mul_le_mul_right (c:=16^5) _ (by decide)
  apply f.trans
  rw [mul_right_comm (2048*(d+8))]
  apply Nat.mul_le_mul_right
  have b := Nat.mul_le_mul (show 64*(d+7)+8≤64*(d+8) by omega)
    (show 31^5≤32*(16:ℕ)^5 by decide)
  exact b.trans (le_of_eq (by ring))

end CodexBAvocetasRelojesCompletos
#print axioms CodexBAvocetasRelojesCompletos.union
#print axioms CodexBAvocetasRelojesCompletos.total
#print axioms CodexBAvocetasRelojesCompletos.cota_final
