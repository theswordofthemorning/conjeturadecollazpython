import CodexBPalabrasDeUnSoloViaje

/- Codex B · R267. Si los dos inicios son menores que 2^h
   y distan d enlaces, h+d cifras iguales bastan para
   recuperar un regreso de enteros. -/
namespace CodexBCuatroCifrasHastaUnaAltura
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (Igual cifra codigo)
open CodexBPalabrasDeCincoLetras (mantiene cotas tiempo)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBInduccionEnCincoLetras (positivo)
open CodexBFinDeLosTres (al_leer baja)
open CodexBCincoLetras (de_sitio)
open CodexBRetornoDeLetras (sitio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n h i d : ℕ}
set_option maxHeartbeats 1650000

theorem corta_racha (p : Sitio x) (l : x<2^h) :
    ∃ i<h, cifra (U^[i] x)≠3 := by
  induction h generalizing x with
  | zero => rw [pow_zero] at l;have := positivo p;omega
  | succ h ih =>
    by_cases a : cifra x=3
    · have f := baja p a
      rw [pow_succ] at l
      obtain ⟨i,t,g⟩ := ih (sitio p) (by omega)
      exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply];exact g⟩
    exact ⟨0,by omega,a⟩

theorem corre (l : 0<d) (u : Igual x (U^[d] x) h) (a : i<h)
    (t : cifra (U^[i] x)≠3) : ∃ j, h≤j ∧ j<h+d ∧ cifra (U^[j] x)≠3 := by
  have recorre (r : ℕ) (e : i+r=h) : ∃ j, h≤j ∧ j<h+d ∧ cifra (U^[j] x)≠3 := by
    induction r using Nat.strong_induction_on generalizing i with
    | h r ih =>
      have g := u i a
      rw [←Function.iterate_add_apply] at g
      have v : cifra (U^[i+d] x)≠3 := g ▸ t
      by_cases z : h ≤ i+d
      · exact ⟨i+d,z,by omega,v⟩
      exact ih (r-d) (by omega) (i:= i+d) (by omega) v (by omega)
  exact recorre (h-i) (by omega)

theorem distingue (p : Sitio x) (q : Sitio y) (l : x<2^h) (r : y<2^h)
    (a : h ≤ i) (b : i<n) (t : cifra (U^[i] x)≠3) (u : Igual x y n) : x=y := by
  have f := al_leer (u i b) t
  have m := (codigo p q (n:= i)).mpr ⟨acorta u b.le,by
    rw [←de_sitio (mantiene p _),←de_sitio (mantiene q _),f]⟩
  have k : 2^h≤9*2^tiempo x i := le_trans
    (Nat.pow_le_pow_right (by decide) (a.trans (cotas _ _).1)) (Nat.le_mul_of_pos_left _ (by decide))
  unfold Nat.ModEq at m
  rwa [Nat.mod_eq_of_lt (l.trans_le k),Nat.mod_eq_of_lt (r.trans_le k)] at m

theorem entero (p : Sitio x) (l : x<2^h) (r : U^[d] x<2^h)
    (a : 0<d) (u : Igual x (U^[d] x) (h+d)) : U^[d] x=x := by
  obtain ⟨i,f,g⟩ := corta_racha p l
  obtain ⟨j,b,c,t⟩ := corre a (acorta u (by omega : h≤h+d)) f g
  exact (distingue p (mantiene p d) l r b c t u).symm

theorem altura (p : Sitio x) (l : x<2^h) (n : ℕ) : U^[n] x<2^(h+n) := by
  induction n with
  | zero => exact l
  | succ n ih =>
    have k := CodexBCuatroPasosDeUve.maximo (mantiene p n)
    rw [Function.iterate_succ_apply',←add_assoc,pow_succ]
    omega

end CodexBCuatroCifrasHastaUnaAltura
#print axioms CodexBCuatroCifrasHastaUnaAltura.corta_racha
#print axioms CodexBCuatroCifrasHastaUnaAltura.corre
#print axioms CodexBCuatroCifrasHastaUnaAltura.distingue
#print axioms CodexBCuatroCifrasHastaUnaAltura.entero
#print axioms CodexBCuatroCifrasHastaUnaAltura.altura

