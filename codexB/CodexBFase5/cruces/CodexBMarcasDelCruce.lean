import CodexBTablaDelCruce

/- Codex B · Se recupera en el otro extremo la marca del testigo
   y se contrasta con las ecuaciones de todo recorrido posible. -/
namespace CodexBMarcasDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCortesPorPadre CodexBCongruenciaDelCruce
open CodexBTablaDePatrones CodexBCambiaTresSiete CodexBPatronPropio
open CodexBSelloDeEntrada (sello ajuste)
open QuinceMenos
variable {r s t x y d b : ℕ}
attribute [local irreducible] T iterar peso pendientes modelos faltan
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem fuera (p : CodexBNudoDeV.En t x) : 4*iterar 16 x%6561∉faltan := by
  have e : iterar 16 x ≡ iterar 16 t [MOD 531441] := CodexBRestosDeEntrada.prefijo p
  have h : 4*iterar 16 x%6561=4*iterar 16 t%6561 := (e.mul_left _).of_dvd (by decide : 6561∣531441)
  rw [h]
  have a := List.all_eq_true.mp tabla _ p.1
  intro g
  rw [(CodexBCincoCopias.marca _).mpr g] at a
  contradiction

theorem mide (p : CodexBNudoDeV.En (CodexBPadresDelCruce.previo r) x)
    (h : 4*iterar 16 x=coef r*y+suma r) : y%243=marca r := by
  let u := 4*iterar 16 (CodexBPadresDelCruce.previo r)
  let n := u+19683-suma r
  have i : coef r*243 ∣ 19683 := by rw [coef];split <;> decide
  have j : 0<coef r := by rw [coef];split <;> decide
  have l : n+suma r=u+19683 := Nat.sub_add_cancel (by rw [suma];split_ifs <;> omega)
  have e : 4*iterar 16 x ≡ u [MOD 531441] :=
    Nat.ModEq.mul_left _ (CodexBRestosDeEntrada.prefijo p)
  have a : u+19683 ≡ u [MOD 19683] := Nat.add_mod_right _ _
  have g := (e.of_dvd (dvd_trans i (by decide : 19683 ∣ 531441))).trans (a.symm.of_dvd i)
  rw [h,←l] at g
  have v := g.add_right_cancel' (suma r)
  have f : coef r∣n := (v.dvd_iff (dvd_mul_right _ _)).mp (dvd_mul_right _ _)
  have b : coef r*(n/coef r)=n := Nat.mul_div_cancel' f
  have z : y ≡ n/coef r [MOD 243] := Nat.ModEq.mul_left_cancel' j.ne' (by rw [b];exact v)
  exact z

theorem ajusta (h : Parecidas (r%9) (s%9))
    (a : sello r x%531441=sello s y%531441) : y%243=(x+salto r s)%243 := by
  have e : ajuste r ≡ 12288*salto r s+ajuste s [MOD 729] := by
    rw [ajuste,ajuste,salto]
    rcases h with f|⟨f,g⟩|⟨f,g⟩
    · rw [f,ite_eq_left (rfl : s%9=s%9),mul_zero,zero_add]
    · rw [f,g];decide
    rw [f,g];decide
  have u : sello s y ≡ sello r x [MOD 729] :=
    Nat.ModEq.of_dvd (by decide : 729 ∣ 531441) (Eq.symm a)
  rw [sello,sello] at u
  have v := u.trans (e.add_left _)
  rw [CodexBUltimoBrazo.V,CodexBUltimoBrazo.V] at v
  have w : 3*(4096*y) ≡ 3*(4096*(x+salto r s)) [MOD 3*243] := by
    apply Nat.ModEq.add_right_cancel' (4096+ajuste s)
    convert v using 1 <;> ring
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 243 4096=1)
    (Nat.ModEq.mul_left_cancel' (by decide : 3≠0) w)

theorem prueba (e : x%243=marca r) (h : Parecidas (r%9) (s%9))
    (a : sello r x%531441=sello s y%531441) (g : (coef s*y+suma s)%6561∉faltan) :
    posible r s := by
  have f : y ≡ x+salto r s [MOD 243] := ajusta h a
  have v : x ≡ marca r [MOD 243] := by rw [Nat.ModEq,←e,Nat.mod_mod]
  have i : 6561 ∣ coef s*243 := by rw [coef];split <;> decide
  have l : (coef s*y+suma s)%6561=(coef s*(marca r+salto r s)+suma s)%6561 :=
    (((f.trans (v.add_right _)).mul_left' _).of_dvd i).add_right _
  rwa [posible,←l]

theorem distingue (p : r∈modelos) (q : s∈modelos) : marcaDoble r s :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp separacion _ p) _ q)

end CodexBMarcasDelCruce
#print axioms CodexBMarcasDelCruce.mide
#print axioms CodexBMarcasDelCruce.ajusta
#print axioms CodexBMarcasDelCruce.distingue

