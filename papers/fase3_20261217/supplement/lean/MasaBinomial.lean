/- Suma de los pesos con dos parámetros naturales. -/
import MargenesDoble
namespace MasaBinomial
open BinomioExcursion TiempoTecho
variable {n w : Nat}

def termino (a b n w : Nat) := elegir n w*a^w*b^(n-w)

theorem entero (n : Nat) : elegir n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [elegir,ih,fuera (by omega : n<n+1)]

theorem simetria (g : w≤n) : elegir n (n-w)=elegir n w := by
  induction n generalizing w with
  | zero => have : w=0 := by omega
            subst w; rfl
  | succ n ih =>
    cases w with
    | zero =>
      rw [Nat.sub_zero,cero,entero]
    | succ w =>
      rw [Nat.add_sub_add_right,elegir]
      by_cases e : w=n
      · subst w
        rw [Nat.sub_self,cero,fuera (by omega : n<n+1),entero]
      rw [show n-w=n-(w+1)+1 by omega,elegir,ih (by omega : w+1≤n),
        show n-(w+1)+1=n-w by omega,ih (by omega : w≤n),Nat.add_comm]

theorem paso (a b n w : Nat) :
    termino a b (n+1) (w+1)=a*termino a b n w+b*termino a b n (w+1) := by
  unfold termino
  rw [elegir,Nat.add_sub_add_right,Nat.add_mul,Nat.add_mul,Nat.pow_succ' (n:=w)]
  congr 1
  · ac_rfl
  by_cases e : w<n
  · rw [show n-w=n-(w+1)+1 by omega,Nat.pow_succ']; ac_rfl
  rw [fuera (by omega : n<w+1)]
  simp

theorem total (a b n : Nat) : suma (termino a b n) (n+1)=(a+b)^n := by
  induction n with
  | zero => simp [suma,termino,elegir]
  | succ n ih =>
    have h : termino a b n (n+1)=0 := by
      unfold termino; rw [fuera (by omega : n<n+1)]; simp
    have z : termino a b (n+1) 0=b*termino a b n 0 := by
      simp [termino,cero,Nat.pow_succ']
    have y := SumaBinomial.cola (termino a b n) (n+1)
    rw [suma,h,Nat.add_zero] at y
    rw [SumaBinomial.cola,z]
    simp only [paso]
    rw [SumaParidades.adicion,MasaParidades.veces,MasaParidades.veces]
    rw [Nat.add_left_comm,← Nat.mul_add,← y,ih,Nat.pow_succ',Nat.add_mul]

theorem maximo (a b n m : Nat)
    (p : ∀ i, i≤n → termino a b n i≤termino a b n m) :
    (a+b)^n≤(n+1)*termino a b n m := by
  rw [← total,← SumaParidades.constante]
  exact SumaParidades.comparar (fun i g => p i (by omega))

end MasaBinomial
#print axioms MasaBinomial.simetria
#print axioms MasaBinomial.total
#print axioms MasaBinomial.maximo
