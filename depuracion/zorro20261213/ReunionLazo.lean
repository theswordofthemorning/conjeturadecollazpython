/- Una barrera de precio con encuentro síncrono demostrado. -/
import DobleLazo
namespace ReunionLazo
open Salidas DobleLazo TechoTerminal
variable {a b k r x v z q : Nat}

theorem sumar (i j x : Nat) : iterar (i+j) x=iterar j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [iterar]
  | succ i ih => rw [Nat.succ_add,iterar,iterar,ih]

theorem racha (h : x+1=2^r*v) : iterar r x+1=3^r*v := by
  induction r generalizing x v with
  | zero => simpa [iterar] using h
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    rw [iterar,Nat.pow_succ,Nat.mul_assoc]
    apply ih
    rw [paso (3*(2^r*v)-1) (by omega),Nat.mul_left_comm (2^r) 3 v]
    omega

theorem ocho (e : 8*(8*a-1)+1=3*q) (l : a%3=1) :
    iterar 8 (4*q-2)=27*a-1 ∧ iterar 8 (4*q-1)=9*a-1 := by
  have h : (3*q-1)/8=8*a-1 := by omega
  have p := VecinasLazo.cinco (q:=q) (by omega) (by omega)
  rw [show 8=5+3 by decide,sumar,sumar 5 3 (4*q-1),p.2.2.1,p.2.2.2.1,h]
  constructor
  · rw [iterar,paso (12*a-1) (by omega),iterar,paso (18*a-1) (by omega),
      iterar,paso (27*a-1) (by omega),iterar]
  · rw [iterar,paso (36*a-4) (by omega),iterar,paso (18*a-2) (by omega),
      iterar,paso (9*a-1) (by omega),iterar]

theorem penultima (f : z=256*b+49) :
    iterar 7 (27*z-1)=162*b+31 ∧ iterar 7 (9*z-1)=486*b+94 := by
  constructor
  · rw [iterar,paso (3456*b+661) (by omega),iterar,paso (5184*b+992) (by omega),
      iterar,paso (2592*b+496) (by omega),iterar,paso (1296*b+248) (by omega),
      iterar,paso (648*b+124) (by omega),iterar,paso (324*b+62) (by omega),
      iterar,paso (162*b+31) (by omega),iterar]
  · rw [iterar,paso (1152*b+220) (by omega),iterar,paso (576*b+110) (by omega),
      iterar,paso (288*b+55) (by omega),iterar,paso (432*b+83) (by omega),
      iterar,paso (648*b+125) (by omega),iterar,paso (972*b+188) (by omega),
      iterar,paso (486*b+94) (by omega),iterar]

def Primera (j x y w : Nat) := iterar j x=w ∧ iterar j y=w ∧
  ∀ i, i<j → iterar i x≠iterar i y

theorem fecha (e : 8*(8*a-1)+1=3*q) (l : a%3=1) (h : a=2^r*v)
    (g : z=3^r*v) (f : z=256*b+49) :
    Primera (r+16) (4*q-2) (4*q-1) (243*b+47) := by
  obtain ⟨i,j⟩ := ocho e l
  have p : 27*a-1+1=2^r*(27*v) := by rw [Nat.mul_left_comm (2^r),← h]; omega
  have t : 9*a-1+1=2^r*(9*v) := by rw [Nat.mul_left_comm (2^r),← h]; omega
  have u := racha p
  have w := racha t
  rw [Nat.mul_left_comm (3^r),← g] at u w
  obtain ⟨d,s⟩ := penultima f
  have x : iterar (r+15) (4*q-2)=162*b+31 := by
    rw [show r+15=8+r+7 by omega,sumar,sumar 8 r,i,
      show iterar r (27*a-1)=27*z-1 by omega,d]
  have y : iterar (r+15) (4*q-1)=486*b+94 := by
    rw [show r+15=8+r+7 by omega,sumar,sumar 8 r,j,
      show iterar r (9*a-1)=9*z-1 by omega,s]
  refine ⟨?_,?_,?_⟩
  · rw [sumar (r+15) 1,x,iterar,iterar,paso (243*b+47) (by omega)]
  · rw [sumar (r+15) 1,y,iterar,iterar,paso (243*b+47) (by omega)]
  intro n m eq
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (by omega : n≤r+15)
  rw [e,sumar,eq] at x
  rw [e,sumar] at y
  omega

theorem periodica (j : Nat) : 729^(32*j+26)%256=49 := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,
    show (729^32)%256=1 by decide +kernel, Nat.one_pow]

theorem familia (j : Nat) :
    let k := 32*j+26
    let q := indice (64^k)
    let z := 729^k
    q%24=19 ∧ Primera (6*k+16) (4*q-2) (4*q-1) (243*(z/256)+47) ∧
      (∀ M, Red M (4*q-2) (4*q-1) → 2*z-1≤M) := by
  let k := 32*j+26
  have l := (parametros k 0 (by unfold k; omega)).1
  have p := lenta k 0 (by unfold k; omega)
  simp only [sitio,valor,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at p l
  have f : 729^k%256=49 := periodica j
  have h : 64^k%9=1 := by omega
  refine ⟨p.1,?_,p.2⟩
  apply fecha (a:=64^k) (v:=1) (z:=729^k) (franja h).2.1 (by omega)
  · rw [Nat.pow_mul,Nat.mul_one]
  · rw [Nat.pow_mul,Nat.mul_one]
  unfold k at *
  omega

#print axioms fecha
#print axioms familia
end ReunionLazo
