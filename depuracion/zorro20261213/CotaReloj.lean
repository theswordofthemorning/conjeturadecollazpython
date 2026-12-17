/- Cota sobre el peso que un prefijo puede aportar a una vuelta.
   El mínimo inferior de las hojas se mantiene como hipótesis. -/
import PeriodoTerminal
namespace CotaReloj
open Salidas VecinasPrefijo PesoFlechas PesoPrefijo
open UltimaHoja (ultima)
open TerminalesHuella (positivo)
def Cabe (a b h j : Nat) := 2^h * 4^j * b ≤ 3^(h+j) * a

variable {a b c h k j l : Nat}

theorem unir (p : Cabe a b h j) (q : Cabe b c k l) : Cabe a c (h+k) (j+l) := by
  unfold Cabe at *
  calc
    _ = 2^h * 4^j * (2^k * 4^l * c) := by rw [Nat.pow_add,Nat.pow_add 4]; ac_rfl
    _ ≤ 2^h * 4^j * (3^(k+l) * b) := Nat.mul_le_mul_left _ q
    _ = 3^(k+l) * (2^h * 4^j * b) := by ac_rfl
    _ ≤ 3^(k+l) * (3^(h+j) * a) := Nat.mul_le_mul_left _ p
    _ = _ := by rw [show h+k+(j+l)=k+l+(h+j) by omega,Nat.pow_add 3 (k+l) (h+j)]; ac_rfl

theorem aflojar (p : Cabe a b h j) (v : c≤b) : Cabe a c h j :=
  Nat.le_trans (Nat.mul_le_mul_left _ v) p

theorem simple (l : b≤a) : Cabe a b 0 0 := by simpa [Cabe] using l

theorem ultimaCota (g : 0<a) : Cabe (a-1) (ultima a-1) 0 (B a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have hijo : ∀ {b}, Baja a b → Cabe (a-1) (ultima b-1) 0 (B b+1) := by
      intro b f
      have k := menor g f
      have q : Cabe (a-1) (b-1) 0 1 := by simpa [Cabe] using k.2.2
      rw [Nat.add_comm (B b) 1]
      exact unir q (ih b k.2.1 k.1)
    rw [ultima,B]
    split
    · exact simple (Nat.le_refl _)
    split
    · exact hijo (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    split
    · exact hijo (by assumption)
    split
    · have l : Baja a ((2*a-1)/3) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
      have v := menor g l
      simpa using unir (simple (by omega : (2*a-1)/3-1≤a-1)) (ih _ v.2.1 v.1)
    exact simple (Nat.le_refl _)

theorem plazo (g : 0<a) (h : Nat) :
    Cabe (a+1) (iterar h a+1) h (pares a h) := by
  induction h with
  | zero => exact simple (Nat.le_refl _)
  | succ h ih =>
    have t := positivo g h
    rw [pares,sumar h 1]
    change Cabe _ (T (iterar h a)+1) _ _
    split
    next p =>
      have q : Cabe (iterar h a+1) (T (iterar h a)+1) 1 1 := by
        simp only [Cabe,T,if_pos p]
        omega
      exact unir ih q
    next p =>
      have q : Cabe (iterar h a+1) (T (iterar h a)+1) 1 0 := by
        simp only [Cabe,T,if_neg p]
        omega
      exact unir ih q

theorem techo (g : 0<a) (v : b≤ultima (iterar h a)) :
    Cabe (a+1) (b-1) h (pares a h+B (iterar h a)) := by
  have p := aflojar (plazo g h) (by omega : iterar h a-1≤iterar h a+1)
  exact unir p (aflojar (ultimaCota (positivo g h)) (Nat.sub_le_sub_right v 1))

theorem maximo (p : Cabe a b h j) (f : ¬Cabe a b h (l+1)) : j≤l := by
  apply Classical.byContradiction
  intro h'
  obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le (show l+1≤j by omega)
  subst j
  apply f
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^n from Nat.pow_pos (by decide))
  unfold Cabe at p
  rw [← Nat.add_assoc h (l+1) n,Nat.pow_add 4 (l+1) n,Nat.pow_add 3 (h+(l+1)) n] at p
  calc
    _ ≤ 4^n * (2^h * 4^(l+1) * b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) n)
    _ = 2^h * (4^(l+1)*4^n) * b := by ac_rfl
    _ ≤ _ := p
    _ = _ := by ac_rfl

end CotaReloj
#print axioms CotaReloj.ultimaCota
#print axioms CotaReloj.plazo
#print axioms CotaReloj.techo
#print axioms CotaReloj.maximo
