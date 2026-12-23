import CodexBCuentaHastaElCorte
import CodexBRedAmpliada

/- Codex B · Las palabras que evitan el corte se leen sólo con
   bits del padre. Su recuento es uniforme en la parte ternaria. -/
namespace CodexBCortePorPadre
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (P Padre)
open CodexBRedPorPrimerCorte (sigue separa minima)
open CodexBEnsayoDeCorte (permite)
open CodexBCuentaHastaElCorte (cuenta cota_indice cambia)
open CodexBRelojSinCota (vista)
open Finset
open scoped Classical
attribute [local irreducible] T iterar peso QuinceMenos.pendientes permite
variable {n r k t x m : ℕ}

def factor (r : ℕ) := 3^(2+peso 16 r)
noncomputable def libres (r n : ℕ) :=
  (range (2^n)).filter (fun k=>sigue permite (iterar 16 r+factor r*k) n)

theorem propiedades (p : Padre r) : 2187∣factor r ∧ factor r%2=1 := by
  have v := (CodexBCincoPuertas.ancho (CodexBNudoDeV.dentro p 0)).1
  exact ⟨Nat.pow_dvd_pow 3 (by omega : 7≤2+peso 16 r),by
    unfold factor
    rw [Nat.pow_mod,show 3%2=1 by rfl,one_pow]
    rfl⟩

theorem bits (h : 2187∣m) (n x t : ℕ) :
    sigue permite (x+m*(2^n*t)) n ↔ sigue permite x n := by
  induction n generalizing x m with
  | zero => simp [sigue]
  | succ n ih =>
    have z := cambia (n:=n) h x 0
    rw [mul_zero,mul_zero,add_zero,add_zero] at z
    rw [show x+m*(2^(n+1)*t)=x+2*m*(2^n*t) by rw [pow_succ'];ring,
      cambia h,z,ih (dvd_mul_of_dvd_left h _)]

theorem lectura (p : Padre r) (t n : ℕ) :
    t%2^n∈libres r n ↔ sigue permite (P r t) (16+n) := by
  have a : sigue permite (P r t) 16 :=
    fun i l=>CodexBCubreHastaVeintiocho.primer_tramo
      (CodexBRedAmpliada.via (CodexBNudoDeV.dentro p t)) l.le
  have e : iterar 16 (P r t) = iterar 16 r+factor r*t :=
    (CodexBResiduoTrazo.avanza r 16 2 t).1
  rw [libres,mem_filter,mem_range,and_iff_right (Nat.mod_lt t (by positivity)),
    separa,and_iff_right a,e]
  have h : iterar 16 r+factor r*t = iterar 16 r+factor r*(t%2^n)+factor r*(2^n*(t/2^n)) := by
    rw [add_assoc,←mul_add,Nat.mod_add_div]
  rw [h,bits (propiedades p).1]

theorem general (p : Padre r) (n : ℕ) :
    1000*25^n*#(libres r n)≤47^n*7020 := by
  obtain ⟨h,a⟩ := propiedades p
  exact (cota_indice n h a (iterar 16 r)).trans
    (Nat.mul_le_mul_left _ (CodexBPotencialDeCorte.cota _).2)

theorem menos_de_una (p : Padre r) : 10^9*#(libres r 373)<2^373 := by
  have b := general p 373
  have f : 10^9*(47^373*7020)<(1000*25^373)*2^373 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=1000*25^373)
  rw [mul_left_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ b) f

theorem entera (p : Padre r) (a : t%2^n∉libres r n) (l : ¬vista (P r t) (16+n)) :
    minima permite (P r t) ∧ CodexBRedesEn31483.primera (P r t) := by
  have u := CodexBRedPorPrimerCorte.conserva l (mt (lectura p t n).mpr a)
  exact ⟨u,CodexBRedAmpliada.conserva (CodexBRedAmpliada.via (CodexBNudoDeV.dentro p _)) u⟩

end CodexBCortePorPadre
#print axioms CodexBCortePorPadre.lectura
#print axioms CodexBCortePorPadre.general
#print axioms CodexBCortePorPadre.menos_de_una
#print axioms CodexBCortePorPadre.entera
