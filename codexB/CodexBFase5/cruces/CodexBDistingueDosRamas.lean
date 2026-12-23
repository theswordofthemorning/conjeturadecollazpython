import CodexBSeparaLosSitiosDeUnViaje

/- Codex B · R287. Dos sitios cualesquiera. Si siguen sin
   distinguirse tras z cifras, la cola restante debe estar
   formada por treses. La potencia 3^z limita esa cola. -/
namespace CodexBDistingueDosRamas
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo)
open CodexBPalabrasDeCincoLetras (mantiene cotas tiempo)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBCuantasCifrasPuedenSubir (cota)
open CodexBAlturaSegunLasCifras (libre)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z r n i : ℕ}
set_option maxHeartbeats 1600000

theorem lectura (p : Sitio x) (q : Sitio y) (a : x<9*2^i) (b : y<9*2^i)
    (e : Igual x y n) (l : i<n) (u : cifra (U^[i] x)≠3) : x=y := by
  have v := al_leer (e i l) u
  have k := (codigo p q (n:= i)).mpr ⟨acorta e l.le,by
    rw [←de_sitio (mantiene p _),←de_sitio (mantiene q _),v]⟩
  have w : 9*2^i≤9*2^tiempo x i :=
    Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (cotas x i).1)
  exact Nat.ModEq.eq_of_lt_of_lt k (a.trans_le w) (b.trans_le w)

theorem resto (p : Sitio x) (q : Sitio y) (a : x<9*2^z) (b : y<9*2^z)
    (e : Igual x y n) (t : x≠y) (u : z+r≤n) : Racha (U^[z] x) r := by
  intro i g
  rw [←Function.iterate_add_apply,add_comm i z]
  have w : 9*2^z≤9*2^(z+i) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  by_contra v
  exact t (lectura p q (a.trans_le w) (b.trans_le w) e (by omega) v)

theorem longitud (p : Sitio x) (a : x<8*2^z) (h : Racha (U^[z] x) r) :
    2^(5*r/2)<32*3^z := by
  have k : 5*r/2 ≤ costo (U^[z] x) r := by unfold costo;split <;> omega
  have f := (Nat.pow_le_pow_right (by decide : 0<2) k).trans
    (Nat.le_of_dvd (tamano (mantiene p z)).1 ((cadena (mantiene p z)).mp h))
  have m := f.trans_lt (tamano (mantiene p z)).2.1
  have w : U^[z] x+1≤8*3^z := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^z)
    calc
      _ ≤ 3^z*(x+1) := libre p (cota _ _)
      _ ≤ 3^z*(8*2^z) := Nat.mul_le_mul_left _ a
      _ = _ := by ring
  omega

theorem exacta (p : Sitio x) (q : Sitio y) (a : x<8*2^z) (b : y<9*2^z)
    (c : 32*3^z ≤ 2^(5*r/2)) (u : z+r≤n) : Igual x y n ↔ x=y := by
  refine ⟨fun e=>?_,fun h _ _=>by rw [h]⟩
  by_contra v
  exact c.not_gt (longitud p a (resto p q (by omega) b e v u))

end CodexBDistingueDosRamas
#print axioms CodexBDistingueDosRamas.lectura
#print axioms CodexBDistingueDosRamas.resto
#print axioms CodexBDistingueDosRamas.longitud
#print axioms CodexBDistingueDosRamas.exacta

