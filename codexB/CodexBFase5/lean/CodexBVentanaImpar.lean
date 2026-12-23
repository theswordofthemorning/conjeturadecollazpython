import CodexBReflejoReloj

/- Codex B · Los ganadores de una racha impar larga ya están
   sincronizados antes de agotar dos veces el reloj anterior. -/
namespace CodexBVentanaImpar
open Salidas Reinicios PrecioCamino PrecioInverso
variable {x y z m n k s h i d v a b : ℕ}

def Gana (d s y x : ℕ) := iterar (d+s) x=iterar s y ∧
    bruto (d+s) x=minimo (d+s) (iterar s y)

theorem margen (k : ℕ) : 2*3^k+2^(k+1)≤3^(k+1)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have p : 2^k≤3^k := Nat.pow_le_pow_left (by decide) _
    have q : 2≤2^(k+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k+1)
    rw [pow_succ 3 (k+1),pow_succ 2 (k+1)]
    rw [pow_succ 3 k] at *
    omega

theorem dos (u : d<2*(k+1)) : 3^d<2^d*(2*3^k) := by
  have j : 3^(2*k+1)<2^(2*k+1)*(2*3^k) := by
    have a := Nat.pow_le_pow_left (show (9:ℕ)≤12 by decide) k
    have p : 0<9^k := by positivity
    rw [pow_succ,pow_succ,pow_mul,pow_mul,show (3:ℕ)^2=9 by decide]
    rw [show (12:ℕ)=2^2*3 by decide,mul_pow] at a
    linarith only [a,p]
  obtain ⟨c,e⟩ := Nat.exists_eq_add_of_le (show d≤2*k+1 by omega)
  rw [e,pow_add,pow_add,mul_right_comm (2^d)] at j
  have t := Nat.pow_le_pow_left (show (2:ℕ)≤3 by decide) c
  exact Nat.lt_of_mul_lt_mul_right (j.trans_le (Nat.mul_le_mul_left _ t))

theorem descuenta (p : 2^d*(z+1)≤3^h*(2^d*y)+3^d)
    (f : 3^h*(y+1)≤z+2^h) : 2*h≤d := by
  by_contra! q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  simp only [Nat.succ_eq_add_one] at p f q
  have a := margen k
  have t := dos q
  have r : 3^(k+1)*y+2*3^k≤z+1 := by rw [mul_add,mul_one] at f;omega
  have l := Nat.mul_le_mul_left (2^d) r
  linarith only [p,t,l]

theorem pocos (p : y+1=2^s*v) (g : Gana d s y x) :
    2*(s-peso s (iterar d x))≤d := by
  obtain ⟨a,c⟩ := g
  rw [sumar] at a
  have w := RelojPar.estrecha p a
  let r := peso s (iterar d x)
  let e := s-r
  have u : bruto d (iterar 0 x)≤3^e*(2^d*y) := by
    have h := PrecioInverso.prolongar d s y
    have b := arriba d y
    have k : minimo (d+s) (iterar s y)≤3^s*(2^d*y) := h.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Cota.tope _ _)) b)
    rw [←c,ultimo] at k
    have j : 3^s=3^r*3^e := by
      rw [←pow_add,Nat.add_sub_of_le (Cota.tope _ _)]
    rw [j,mul_assoc] at k
    exact Nat.le_of_mul_le_mul_left k (show 0<3^r by positivity)
  exact descuenta ((CodexBMaximo.techo d x).trans (Nat.add_le_add_right u _)) w.1

theorem antes (h : 2^s∣y+1) (g : Gana d s y x)
    (l : 2*d≤i) (u : i≤s) : Gana d i y x := by
  obtain ⟨v,p⟩ := h
  have w := pocos p g
  obtain ⟨f,k⟩ := g
  rw [sumar] at f
  have e : iterar (d+i) x=iterar i y := by
    rw [sumar]
    exact CodexBReflejoReloj.acorta p f u (by omega)
  refine ⟨e,?_⟩
  obtain ⟨a,t⟩ := Nat.exists_eq_add_of_le u
  subst s
  rw [←e]
  apply CodexBRelevo.prefijo (j:=a)
  rw [add_assoc,sumar d (i+a),f,k]

theorem estable (h : 2^s∣y+1) (l : 2*d≤i) (u : i≤s) :
    Gana d s y x ↔ Gana d i y x := by
  refine ⟨fun g=>antes h g l u,?_⟩
  rintro ⟨f,r⟩
  obtain ⟨z,g,m⟩ := logrado (d+s) (iterar s y)
  obtain ⟨a,b⟩ := antes h (show Gana d s y z from ⟨g,m.symm⟩) l u
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le u
  subst s
  refine ⟨by rw [←add_assoc,sumar,f,sumar],?_⟩
  rw [m,←add_assoc,ultimo,ultimo (d+i) k z,a,f,r,b]

end CodexBVentanaImpar

#print axioms CodexBVentanaImpar.descuenta
#print axioms CodexBVentanaImpar.pocos
#print axioms CodexBVentanaImpar.antes
#print axioms CodexBVentanaImpar.estable
