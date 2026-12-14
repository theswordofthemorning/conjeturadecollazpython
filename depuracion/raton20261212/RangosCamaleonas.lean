/- Las dos órbitas se comparan con el reloj de T y el ordinal de cada impar. -/
import CuentaCamaleonas
namespace Camaleonas
open Salidas TresUnos

def Distintas (t x y : Nat) := iterar t x ≠ iterar t y ∨ peso t x ≠ peso t y

def marca (t x : Nat) := if iterar t x%2=1 then peso t x+1 else 0

def diferencias : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | t+1,x,y => diferencias t x y + if marca t x=marca t y then 0 else 1

theorem siguiente (t x : Nat) : peso (t+1) x=peso t x+iterar t x%2 := by
  rw [InicioTernario.peso_suma,peso,peso,Nat.zero_add]

theorem diferencia_pesos (t x y : Nat) :
    peso t x ≤ peso t y+diferencias t x y ∧ peso t y ≤ peso t x+diferencias t x y := by
  induction t with
  | zero => simp [diferencias,peso]
  | succ t ih =>
    rw [siguiente,siguiente,diferencias]
    unfold marca
    split <;> split <;> split <;> omega

theorem unidad_impar (t x : Nat) : 0<peso t x → iterar t x%3≠0 := by
  induction t with
  | zero => simp [peso]
  | succ t ih =>
    rw [siguiente,sumar t 1]
    change 0<peso t x + iterar t x%2 → T (iterar t x)%3≠0
    unfold T
    split <;> omega

theorem deshacer {a b x y : Nat} (he : 3^a*x=3^b*y)
    (hu : a<b → x%3≠0) : b≤a := by
  apply Nat.le_of_not_gt
  intro h
  have hh := hu h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc, Nat.mul_assoc] at he
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) he
  omega

theorem separar_rangos {t h x y : Nat} (ht : t≤h) (hd : Distintas t x y) :
    3^(h-peso t x)*iterar t x ≠ 3^(h-peso t y)*iterar t y := by
  intro he
  have hx := Dirigir.peso_le t x
  have hy := Dirigir.peso_le t y
  have h₁ := deshacer he (fun _ => unidad_impar t x (by omega))
  have h₂ := deshacer he.symm (fun _ => unidad_impar t y (by omega))
  have hp : peso t x=peso t y := by omega
  rw [hp] at he
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) he
  unfold Distintas at hd
  omega

theorem persistir {t h x y : Nat} (ht : t≤h) (hd : Distintas h x y) : Distintas t x y := by
  apply Classical.byContradiction
  intro he
  unfold Distintas at he hd
  have hv : iterar t x=iterar t y := by omega
  have hp : peso t x=peso t y := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [sumar,sumar,InicioTernario.peso_suma,InicioTernario.peso_suma,hp,hv] at hd
  exact hd.elim (fun h => h rfl) (fun h => h rfl)

def saldo (h t x y : Nat) : Int :=
  (2:Int)^t * ((3^(h-peso t x)*iterar t x : Nat) - (3^(h-peso t y)*iterar t y : Nat) : Int)

theorem saldo_no_nulo {t h x y : Nat} (ht : t≤h) (hd : Distintas h x y) :
    saldo h t x y≠0 := by
  have := separar_rangos ht (persistir ht hd)
  apply Int.mul_ne_zero (by exact Int.pow_ne_zero (by decide))
  omega

theorem mover {h t : Nat} (ht : t<h) (x : Nat) :
    2*(3^(h-peso (t+1) x)*iterar (t+1) x) =
    3^(h-peso t x)*iterar t x + 3^(h-peso (t+1) x)*(iterar t x%2) := by
  have hh := Dirigir.peso_le t x
  rw [siguiente,sumar t 1]
  generalize iterar t x=z
  by_cases hp : z%2=0
  · have he : 2*iterar 1 z=z := by change 2*T z=z; unfold T; rw [if_pos hp]; omega
    rw [hp,Nat.add_zero,Nat.mul_zero,Nat.add_zero,Nat.mul_left_comm,he]
  have he : 2*iterar 1 z=3*z+1 := by change 2*T z=_; unfold T; rw [if_neg hp]; omega
  rw [show z%2=1 by omega, Nat.mul_left_comm,he,Nat.mul_add,Nat.mul_one,
      show h-peso t x=h-(peso t x+1)+1 by omega,Nat.pow_succ 3,Nat.mul_assoc]

def aporte (h t x : Nat) := 3^(h-peso (t+1) x)*(iterar t x%2)

theorem iguales {t x y : Nat} (h : marca t x=marca t y) (j : Nat) :
    aporte j t x=aporte j t y := by
  unfold marca at h
  unfold aporte
  rw [siguiente,siguiente]
  by_cases a : iterar t x%2=1
  · have b : iterar t y%2=1 := by split at h <;> split at h <;> omega
    rw [if_pos a,if_pos b] at h
    rw [a,b,h]
  · have b : iterar t y%2≠1 := by split at h <;> split at h <;> omega
    rw [show iterar t x%2=0 by omega,show iterar t y%2=0 by omega,Nat.mul_zero,Nat.mul_zero]

theorem evolucion {h t : Nat} (ht : t<h) (x y : Nat) :
    saldo h (t+1) x y = saldo h t x y +
    (2:Int)^t*((aporte h t x:Int)-aporte h t y) := by
  have hx := congrArg Int.ofNat (mover ht x)
  have hy := congrArg Int.ofNat (mover ht y)
  unfold saldo aporte
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at hx hy ⊢
  rw [Int.pow_succ,Int.mul_assoc,Int.mul_sub (2:Int),hx,hy,← Int.mul_add]
  congr 1
  omega

#print axioms diferencia_pesos
#print axioms saldo_no_nulo
#print axioms evolucion
end Camaleonas
