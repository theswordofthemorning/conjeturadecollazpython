/- Un intervalo de marcas iguales da separación efectiva por divisibilidad. -/
import TamanoMitades
namespace Camaleonas
open Salidas TresUnos

def Comun (t l x y : Nat) := ∀ i, i<l → marca (t+i) x=marca (t+i) y

theorem datos_comunes {t l x y : Nat} (hc : Comun t l x y) :
    (peso t x=peso t y ∧ peso (t+l) x=peso (t+l) y) ∨
    (peso (t+l) x=peso t x ∧ peso (t+l) y=peso t y) := by
  induction l with
  | zero => right; simp
  | succ l ih =>
    have hi := ih (fun i h => hc i (by omega))
    have he := hc l (by omega)
    rw [←Nat.add_assoc,siguiente,siguiente]
    unfold marca at he
    split at he <;> split at he <;> omega

theorem saldo_comun {t l h x y : Nat} (hc : Comun t l x y) (hl : t+l≤h) :
    saldo h (t+l) x y=saldo h t x y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [←Nat.add_assoc,evolucion (by omega : t+l<h),iguales (hc l (by omega)),
        Int.sub_self,Int.mul_zero,Int.add_zero]
    exact ih (fun i h => hc i (by omega)) (by omega)

theorem separar_comun {t l h x y : Nat} (hc : Comun t l x y) (hl : t+l≤h)
    (hd : Distintas h x y) (hp : peso t x=peso t y) :
    2^l≤max (iterar t x) (iterar t y) := by
  have he := saldo_comun hc hl
  have hz := persistir (by omega : t≤h) hd
  unfold Distintas at hz
  have hb : 0<brecha (iterar t x) (iterar t y) := by unfold brecha; omega
  have hu : brecha (iterar t x) (iterar t y)≤max (iterar t x) (iterar t y) := by
    unfold brecha; omega
  apply Nat.le_trans _ hu
  apply Nat.le_of_dvd hb
  apply (Nat.Coprime.pow l (h-peso t y) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
  unfold saldo at he
  rw [hp,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,←Int.mul_sub,
      Int.pow_add,Int.mul_assoc] at he
  have hi := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int)≠0)) he
  have ha := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ha
  exact ⟨_,ha.symm⟩

theorem techo_iterar (t x : Nat) : iterar t x≤2^t*x := by
  induction t generalizing x with
  | zero => simp [iterar]
  | succ t ih =>
    have hh : T x≤2*x := by unfold T; split <;> omega
    rw [iterar,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ hh)

theorem extremos_comunes {j t l x : Nat} (hn : NivelDePeso j (peso j x))
    (hc : Comun t l x (iterar (j/2) x)) (ht : t+l≤j/2) (hl : 4*(j/2)≤5*l) :
    peso t x=peso t (iterar (j/2) x) ∧
    2*peso (j/2) x ≤ peso j x + (j/2-(t+l)) := by
  have paso (z : Nat) : peso (t+l) z≤peso (j/2) z ∧
      peso (j/2) z≤peso (t+l) z+(j/2-(t+l)) := by
    have he := InicioTernario.peso_suma (t+l) (j/2-(t+l)) z
    rw [Nat.add_sub_of_le ht] at he
    have := Dirigir.peso_le (j/2-(t+l)) (iterar (t+l) z)
    omega
  have := paso x
  have := paso (iterar (j/2) x)
  have := partir_peso j x
  have := Dirigir.peso_le t x
  have := Dirigir.peso_le t (iterar (j/2) x)
  have := datos_comunes hc
  obtain ⟨k,hk,hr⟩ := hn
  omega

#print axioms separar_comun
#print axioms extremos_comunes
end Camaleonas
