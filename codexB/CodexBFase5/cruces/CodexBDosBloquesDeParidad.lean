import CodexBUnionesSinSello
import CodexBBitsDeLaRed

/- Codex B · R224. Dos copias contiguas de la misma palabra de paridad.
   La segunda copia deja invariante el denominador reducido y
   multiplica exactamente el factor cancelado. -/
namespace CodexBDosBloquesDeParidad
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBRepartoDirecto (entera exceso)
open CodexBDenominadorDelDibujo (margen comun den)
open CodexBCorreccionDeUnaVuelta (menor)
open CodexBUnaSolaCancelacion (Sello regla)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y n i : ℕ}
set_option maxHeartbeats 1350000

def Iguales (x y n : ℕ) := ∀ i<n, iterar i x%2 = iterar i y%2
def Doble (x n : ℕ) := Iguales x (iterar n x) n

theorem pesos (h : x ≡ y [MOD 2^n]) : peso n x=peso n y := by
  have l {a b : ℕ} (r : a≤b) (u : a ≡ b [MOD 2^n]) : peso n a=peso n b := by
    obtain ⟨k,f⟩ := (Nat.modEq_iff_dvd' r).mp u
    have t := (alzar n a k).2
    rw [←f,Nat.add_sub_of_le r] at t
    exact t.symm
  exact (le_total x y).elim (fun t=>l t h) (fun t=>(l t h.symm).symm)

theorem suma (x i : ℕ) : peso (i+1) x=peso i x+iterar i x%2 := by
  rw [Cota.sumaPeso];simp [peso]

theorem criterio : Iguales x y n ↔ x ≡ y [MOD 2^n] := by
  constructor
  · intro h
    apply CodexBBitsDeLaRed.entero
    intro i l
    induction i with
    | zero => rw [peso,peso]
    | succ i ih => rw [suma,suma,ih (by omega),h i l]
  intro h i l
  have a := pesos (Nat.ModEq.of_dvd (pow_dvd_pow 2 l) h)
  rw [suma,suma,pesos (Nat.ModEq.of_dvd (pow_dvd_pow 2 l.le) h)] at a
  exact Nat.add_left_cancel a

theorem peso_doble (h : Doble x n) : peso (n+n) x=peso n x+peso n x := by
  rw [Cota.sumaPeso,←pesos (criterio.mp h)]

theorem veces (h : Doble x n) :
    exceso (n+n) x=(2^n+3^peso n x)*exceso n x := by
  apply Nat.add_left_cancel (n:=3^peso (n+n) x*x)
  rw [←entera,peso_doble h,pow_add,pow_add,sumar,mul_assoc,entera,
    ←pesos (criterio.mp h),←CodexBConstanteDeLaVuelta.paridad (criterio.mp h)]
  calc
    _ = 3^peso n x*(2^n*iterar n x)+2^n*exceso n x := by ring
    _ = _ := by rw [entera];ring

theorem producto (a b : ℕ) :
    Nat.dist (a*a) (b*b)=(a+b)*Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le (Nat.mul_le_mul h h),Nat.dist_eq_sub_of_le h,Nat.mul_sub]
    rw [add_mul,add_mul,mul_comm b a];omega
  rw [Nat.dist_comm,Nat.dist_comm a,add_comm a]
  rw [Nat.dist_eq_sub_of_le (Nat.mul_le_mul h h),Nat.dist_eq_sub_of_le h,Nat.mul_sub]
  rw [add_mul,add_mul,mul_comm b a];omega

theorem factor (h : Doble x n) :
    margen (n+n) x=(2^n+3^peso n x)*margen n x := by
  rw [margen,peso_doble h,pow_add,pow_add,producto];rfl

theorem cancela (h : Doble x n) :
    comun (n+n) x=(2^n+3^peso n x)*comun n x := by
  rw [comun,factor h,veces h,Nat.gcd_mul_left];rfl

theorem conserva (h : Doble x n) : den (n+n) x=den n x := by
  rw [den,factor h,cancela h,Nat.mul_div_mul_left _ _ (by positivity)];rfl

theorem doble_sello (h : Doble x n) :
    Sello x (n+n) ↔ 3^peso n x<2^n := by
  rw [Sello,peso_doble h,pow_add,pow_add]
  constructor
  · intro f
    exact lt_of_not_ge (fun l=>f.1.not_ge (Nat.mul_le_mul l l))
  intro a
  have g : 0<comun n x := by
    unfold comun
    apply Nat.gcd_pos_of_pos_left
    exact Nat.dist_pos_of_ne a.ne'
  have u : 2^n ≤ comun (n+n) x := by
    rw [cancela h]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ g)
  exact ⟨Nat.mul_lt_mul_of_lt_of_lt a a,by rw [pow_two];exact Nat.mul_le_mul u u⟩

theorem baja (p : 0<x) (h : Doble x n) (a : 3^peso n x<2^n) :
    iterar n x=x ∨ iterar n x+2^n≤x := by
  have g : 2^n≤(2^n)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by positivity)
  exact regla p a (menor a g).le (CodexBCongruenciaDeTramos.distancia.mp (criterio.mp h))

end CodexBDosBloquesDeParidad
#print axioms CodexBDosBloquesDeParidad.criterio
#print axioms CodexBDosBloquesDeParidad.veces
#print axioms CodexBDosBloquesDeParidad.factor
#print axioms CodexBDosBloquesDeParidad.cancela
#print axioms CodexBDosBloquesDeParidad.conserva
#print axioms CodexBDosBloquesDeParidad.doble_sello
#print axioms CodexBDosBloquesDeParidad.baja

