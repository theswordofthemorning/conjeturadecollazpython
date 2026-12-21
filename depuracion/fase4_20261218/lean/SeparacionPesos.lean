import PesosDistintos
import PlazoPadres

/- Aplicación del coste de las capas de pesos a los mínimos de clase.
   La segunda cota de longitud es condicional al panel F4-70.
   La primera usa sólo el intervalo comprobado en la base de la fase 3. -/
namespace SeparacionPesos
open Salidas Reinicios CitasProporcionales PesosDistintos Raices IgualdadIdentitaria
open QuinceMenos
variable {m X x i n h w a b c d : ℕ}

theorem partir (hp : ∀ i≤n, X ≤ iterar i x) :
    2^n*X^(peso n x)*iterar n x ≤ (3*X+1)^(peso n x)*x := by
  induction n generalizing x with
  | zero => simp [iterar,peso]
  | succ n ih =>
    have k : X≤x := hp 0 (Nat.zero_le _)
    have uno : 2*X^(x%2)*T x ≤ (3*X+1)^(x%2)*x := by
      by_cases e : x%2=0
      · rw [e,pow_zero,pow_zero,T,ite_eq_left e];omega
      · have z : 2*T x=3*x+1 := by rw [T,ite_eq_right e];omega
        rw [show x%2=1 by omega,pow_one,pow_one,mul_right_comm,z]
        nlinarith only [k]
    have v := ih (x:=T x) (fun j h => hp (j+1) (by omega))
    rw [iterar,peso,pow_succ,pow_add,pow_add]
    calc
      _ = 2*X^(x%2)*(2^n*X^(peso n (T x))*iterar n (T x)) := by ac_rfl
      _ ≤ 2*X^(x%2)*((3*X+1)^(peso n (T x))*T x) := Nat.mul_le_mul_left _ v
      _ = (3*X+1)^(peso n (T x))*(2*X^(x%2)*T x) := by ac_rfl
      _ ≤ (3*X+1)^(peso n (T x))*((3*X+1)^(x%2)*x) := Nat.mul_le_mul_left _ uno
      _ = _ := by ac_rfl

theorem vecinos (b0 : 0<b) (w0 : 0<w)
    (p : 2^a<3^b) (q : (3*X+1)^d < 2^c*X^d) (r : b*c=a*d+1)
    (e : 3^w<2^n) (g : 2^n*X^w≤(3*X+1)^w) : b+d≤w := by
  have left : a*w < b*n := by
    have u := (Nat.pow_lt_pow_left p w0.ne').trans (Nat.pow_lt_pow_left e b0.ne' |>
      fun z => by rw [←pow_mul, mul_comm w b, pow_mul] at z;exact z)
    rw [←pow_mul,←pow_mul, mul_comm n b] at u
    exact Nat.lt_of_not_le (fun z => u.not_ge (Nat.pow_le_pow_right (by decide) z))
  have right : d*n < c*w := by
    have u := Nat.pow_le_pow_left g d
    have v := Nat.pow_lt_pow_left q w0.ne'
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm w d, mul_comm n d] at u
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at v
    have e := Nat.lt_of_mul_lt_mul_right (u.trans_lt v)
    exact Nat.lt_of_not_le (fun z => e.not_ge (Nat.pow_le_pow_right (by decide) z))
  have f := Nat.mul_le_mul_left d left
  have j := Nat.mul_le_mul_left b right
  have u := congrArg (fun z => z*w) r
  linarith only [f,j,u]

theorem plazo (hm : Minimo m) (hx : X≤m) (b0 : 0<b)
    (p : 2^a<3^b) (q : (3*X+1)^d < 2^c*X^d) (r : b*c=a*d+1) :
    Distancia m (b+d) := by
  intro h n hn e
  let y := iterar h m
  have hy : 0<y := BasesPadres.positivo _ _ hm.1
  have hw : 0<peso n y := by
    by_contra! z
    have g := todo_par (Nat.eq_zero_of_le_zero z)
    change iterar n y=y at e
    rw [e] at g
    have u := Nat.eq_of_mul_eq_mul_right hy (g.trans (one_mul _).symm)
    cases n with
    | zero => omega
    | succ _ => rw [pow_succ] at u;omega
  apply vecinos b0 hw p q r
  · have g := estricto hw
    change iterar n y=y at e
    rw [e] at g
    exact Nat.lt_of_mul_lt_mul_right g
  · have f : ∀ i≤n, X ≤ iterar i y := by
      intro i _
      rw [show y=iterar h m by rfl,←Salidas.sumar]
      exact hx.trans (hm.2 _ (BasesPadres.positivo _ _ hm.1) (adelante _ _))
    have g := partir f
    change iterar n y=y at e
    rw [e] at g
    exact Nat.le_of_mul_le_mul_right g hy


theorem corto (hm : Minimo m) (h : 1<m) : Distancia m 2301 := by
  exact plazo (a:=1054) (b:=665) (c:=2593) (d:=1636) hm
    (show 589824≤m from (obligado hm h).1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

theorem piso_panel (hm : Minimo m) (h : 1<m) (hc : DescensosPadres.cubre) :
    1236950581248 ≤ m := by
  have hr := esta (obligado hm h).2
  by_contra! g
  have v : m/MF<2^21 := by change m/589824<2^21;omega
  obtain ⟨a,ha,hd⟩ := DescensosPadres.descenso hr (hc _ hr _ v)
  have d : Cota.inicio (m%MF) (m/MF)=m := Nat.mod_add_div m MF
  rw [d] at hd
  exact hd.not_ge (hm.2 _ (BasesPadres.positivo _ _ hm.1) (adelante _ _))

set_option exponentiation.threshold 18000000
set_option maxHeartbeats 0 in
theorem largo (hm : Minimo m) (h : 1<m) (hc : DescensosPadres.cubre) :
    Distancia m 10781274 := by
  exact plazo (a:=16785921) (b:=10590737) (c:=301994) (d:=190537) hm
    (piso_panel hm h hc) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)

end SeparacionPesos
#print axioms SeparacionPesos.corto
#print axioms SeparacionPesos.piso_panel
#print axioms SeparacionPesos.largo
