import CodexBAvocetasDosRamasPorOchoPasos

/- Codex B · R747 · Avocetas. Una respuesta positiva para las rachas obliga a una cota exponencial en todas las fechas altas. El desfase, el margen y los prefijos permanecen fijos. -/
namespace CodexBAvocetasMuchasEnCadaFecha
open Finset
open CodexBAvocetasDelBitAlTramo (bit tres)
open CodexBAvocetasUnBloqueDecide (pesoMinimo)
open CodexBAvocetasDecisionDeUnDesfase (decide_uno)
open CodexBAvocetasCicloDelDesfase (finita prolonga)
open CodexBAvocetasDosRamasPorOchoPasos (arbol)
open CodexBAvocetasLasFibrasDelCatalogo (total dato)
open CodexBAvocetasLaParteBaja (Dato)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def demora (g M : ℕ) := 8*(pesoMinimo g M+2*3^(g+5))+19

variable {g M p q j : ℕ}

theorem cercano (b : bit g M p q=true) (t : ℕ) :
    ∃ w, t≤w ∧ w≤t+pesoMinimo g M+2*3^(g+5) ∧ ∃ y, Dato g M p q (w+1) y := by
  have a : 0<g+5 := by omega
  obtain ⟨u,l,r,y,h⟩ := (finita a (tres g) M p q).mp ((decide_uno a (tres g) M p q).mp b)
  obtain ⟨e,c,d,f⟩ := prolonga a (tres g) l h
  have z := Nat.mod_add_div t e
  have v := Nat.mod_lt t c
  have m : t<u+e*(t/e+1) := by rw [Nat.mul_succ];omega
  refine ⟨u+e*(t/e+1)-1,by omega,?_,?_⟩
  · rw [Nat.mul_succ]
    unfold pesoMinimo
    omega
  rw [Nat.sub_add_cancel (by omega)]
  exact f _

theorem muchas (b : bit g M p q=true) (t : ℕ) (l : demora g M+8*t≤j) :
    2^t≤total g M p q j := by
  obtain ⟨w,u,e,y,h⟩ := cercano b t
  unfold demora at l
  have a := arbol h.unidad (show 8*w+18≤j-1 by omega)
  have z := (Nat.pow_le_pow_right (by decide : 0<2) u).trans a
  rw [←Nat.sub_add_cancel (show 1≤j by omega)]
  exact z.trans (card_le_card (dato (j:=j-1) h))

end CodexBAvocetasMuchasEnCadaFecha
#print axioms CodexBAvocetasMuchasEnCadaFecha.cercano
#print axioms CodexBAvocetasMuchasEnCadaFecha.muchas
