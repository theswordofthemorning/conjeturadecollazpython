import Reinicios

namespace HormigasPaso
open Salidas Reinicios

/- Se conserva la orientación original. g es el peso adicional del
   segundo y d el término libre en la relación entre los dos sitios. -/
def P (n : Nat) : Int := ↑(3^n : Nat)
def rel (g d : Int) (x y : Nat) : Prop :=
  P (-g).toNat * y = P g.toNat * x + d

def otro (d : Int) (i : Nat) : Nat := ((d+i)%2).toNat
def nivel (g : Int) (i b : Nat) := g+b-i
def exponente (g : Int) (i b : Nat) :=
  (nivel g i b).toNat+i-g.toNat
def fijo (g : Int) (i b : Nat) : Int :=
  let h:=nivel g i b
  P (-h).toNat*b - P h.toNat*i
def constante (g d : Int) (i b : Nat) : Int :=
  (P (exponente g i b)*d + fijo g i b)/2

def altura (g d : Int) (i : Nat) := nivel g i (otro d i)
def cambio (g d : Int) (i : Nat) := constante g d i (otro d i)

theorem niveles (g : Int) (i b : Nat) (hi : i<2) (hb : b<2) :
    let e:=exponente g i b
    let h:=nivel g i b
    e≤1 ∧ (-g).toNat+e=(-h).toNat+b ∧ g.toNat+e=h.toNat+i ∧
    2*e + g.natAbs = h.natAbs+i+b := by
  dsimp only [exponente,nivel]
  omega

theorem impar (k : Nat) : P k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold P at *
    rw [Nat.pow_succ,Int.natCast_mul]
    omega

theorem potencia (n m : Nat) : P (n+m)=P n*P m := by
  simp only [P,Nat.pow_add,Int.natCast_mul]

theorem mismo_bit {x y : Nat} {g d : Int} (h : rel g d x y) :
    y%2=otro d (x%2) := by
  have e:=congrArg (fun t : Int => t%2) h
  simp only [Int.mul_emod _ (y:Int) 2, Int.add_emod (P g.toNat * x) d 2,
      Int.mul_emod _ (x:Int) 2, impar, Int.one_mul] at e
  unfold otro
  omega

theorem escala (x : Nat) : 2*(T x : Int)=P (x%2)*x + ↑(x%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · simp [T,h,P]; omega
  · simp [T,h,P]; omega

theorem paso {x y : Nat} {g d : Int} (h : rel g d x y) :
    rel (altura g d (x%2)) (cambio g d (x%2)) (T x) (T y) := by
  unfold altura cambio
  rw [←mismo_bit h]
  let u:=nivel g (x%2) (y%2)
  let e:=exponente g (x%2) (y%2)
  obtain ⟨_,a,b,_⟩:=niveles g (x%2) (y%2) (by omega) (by omega)
  have ag : P (-g).toNat * P e = P (-u).toNat * P (y%2) := by
    rw [←potencia,←potencia,a]
  have bg : P g.toNat * P e = P u.toNat * P (x%2) := by
    rw [←potencia,←potencia,b]
  unfold rel at h
  have eq : 2*(P (-u).toNat * (T y : Int) - P u.toNat * (T x : Int)) =
      P e*d + fijo g (x%2) (y%2) := by
    change _ = P e*d+(P (-u).toNat*(y%2 : Nat)-P u.toNat*(x%2 : Nat))
    have hx:=escala x
    have hy:=escala y
    grind
  change P (-u).toNat * (T y:Int) = P u.toNat * (T x:Int) +
    (P e*d + fijo g (x%2) (y%2))/2
  omega

theorem desplazamiento (g : Int) (i b : Nat) (u z : Int) :
    constante g (u+2*z) i b =
      constante g u i b + P (exponente g i b)*z := by
  let p := P (exponente g i b)
  have e : p*(u+2*z)+fijo g i b = (p*u+fijo g i b)+2*(p*z) := by grind
  unfold constante
  rw [e,Int.add_mul_ediv_left _ _ (by decide)]

theorem doble (g d : Int) (i : Nat) :
    2*cambio g d i = P (exponente g i (otro d i))*d + fijo g i (otro d i) := by
  let b:=otro d i
  let e:=exponente g i b
  let h:=nivel g i b
  have f (n : Nat) (x : Int) : (P n*x)%2=x%2 := by
    rw [Int.mul_emod,impar,Int.one_mul,Int.emod_emod]
  have a : (P e*d + (P (-h).toNat*b-P h.toNat*i))%2=0 := by
    rw [Int.add_emod,Int.sub_emod,f,f,f]
    unfold b otro
    omega
  change 2*((P e*d + (P (-h).toNat*b-P h.toNat*i))/2) =
    P e*d + (P (-h).toNat*b-P h.toNat*i)
  omega

inductive Fuerza : Nat → Int → Int → Prop where
  | fin : Fuerza 0 0 0
  | sigue {k : Nat} {g d : Int} {i : Nat} (hi : i<2)
      (h : Fuerza k (altura g d i) (cambio g d i)) : Fuerza (k+1) g d


theorem multiplica (a r : Nat) (ha : a%2=1) :
    (3^r*a)%2=1 := by
  have p:=impar r
  unfold P at p
  rw [Nat.mul_mod,ha,Nat.mul_one]
  omega

theorem partir (x a r t : Nat) :
    (x+a*(r+2*t))%2=(x+a*r)%2 ∧
    T (x+a*(r+2*t))=T (x+a*r)+3^((x+a*r)%2)*a*t := by
  rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm a 2, Nat.mul_assoc (3^_)]
  simpa using bit (x+a*r) 0 (a*t)

theorem realiza {n : Nat} {g d : Int} (h : Fuerza n g d)
    {x y a b : Nat} (ha : a%2=1) (hb : b%2=1)
    (par : ∀ t, rel g d (x+a*t) (y+b*t)) :
    ∃ r < 2^n, ∀ q,
      iterar n (x+a*(r+2^n*q)) = iterar n (y+b*(r+2^n*q)) ∧
      (peso n (x+a*(r+2^n*q)) : Int) = g + peso n (y+b*(r+2^n*q)) := by
  induction h generalizing x y a b with
  | fin =>
    refine ⟨0,by decide,?_⟩
    intro q
    specialize par (0+2^0*q)
    simp [rel,P] at par
    simp [iterar,peso]
    omega
  | @sigue n g d i hi hs ih =>
    let u:=(i+x)%2
    have ix : (x+a*u)%2=i := by
      rw [Nat.add_mod,Nat.mul_mod,ha]
      unfold u
      omega
    have iy : (y+b*u)%2=otro d i := by rw [mismo_bit (par u),ix]
    have nuevo : ∀ t, rel (altura g d i) (cambio g d i)
        (T (x+a*u)+3^((x+a*u)%2)*a*t) (T (y+b*u)+3^((y+b*u)%2)*b*t) := by
      intro t
      have v := paso (par (u+2*t))
      rw [(partir x a u t).1,(partir x a u t).2,(partir y b u t).2,ix] at v
      rw [ix]
      exact v
    obtain ⟨r,hr,hq⟩:=ih (multiplica _ _ ha) (multiplica _ _ hb) nuevo
    refine ⟨u+2*r,?_,?_⟩
    · rw [Nat.pow_succ']
      unfold u
      omega
    intro q
    rw [show u+2*r+2^(n+1)*q=u+2*(r+2^n*q) by rw [Nat.pow_succ',Nat.mul_add 2,
         Nat.mul_assoc 2 (2^n),Nat.add_assoc]]
    specialize hq q
    let t:=r+2^n*q
    rw [iterar,iterar,peso,peso,(partir x a u t).1,(partir x a u t).2,
      (partir y b u t).1,(partir y b u t).2]
    refine ⟨hq.1,?_⟩
    have hw:=hq.2
    unfold altura nivel at hw
    unfold t
    omega

theorem iniciales (x y a j : Nat) :
    ∃ d : Int, ∀ t, rel ((peso j y:Int)-peso j x) d
      (iterar j x+(3^peso j x*a)*t) (iterar j y+(3^peso j y*a)*t) := by
  let g:=(peso j y:Int)-peso j x
  have h : (-g).toNat+peso j y=g.toNat+peso j x := by unfold g; omega
  have e : P (-g).toNat * P (peso j y)=P g.toNat * P (peso j x) := by
    rw [←potencia,←potencia,h]
  refine ⟨P (-g).toNat*iterar j y-P g.toNat*iterar j x,?_⟩
  intro t
  change rel g _ _ _
  unfold rel
  simp only [Int.natCast_add,Int.natCast_mul]
  unfold P at *
  grind

theorem a_casilla {n x y a j : Nat} {d : Int} (ha : a%2=1)
    (h : Fuerza n ((peso j y:Int)-peso j x) d)
    (par : ∀ t, rel ((peso j y:Int)-peso j x) d
      (iterar j x+(3^peso j x*a)*t) (iterar j y+(3^peso j y*a)*t)) :
    ∃ r < 2^n, ∀ q, let s:=2^j*a*(r+2^n*q)
      iterar (j+n) (x+s) = iterar (j+n) (y+s) ∧
      peso (j+n) (x+s) = peso (j+n) (y+s) := by
  have pw (i k z : Nat) : peso (i+k) z = peso i z + peso k (iterar i z) := by
    induction i generalizing z with
    | zero => simp [peso,iterar]
    | succ i ih =>
      rw [Nat.succ_add,peso,peso,iterar,ih,Nat.add_assoc]
  obtain ⟨r,hr,hq⟩:=realiza h (multiplica _ _ ha) (multiplica _ _ ha) par
  refine ⟨r,hr,fun q => ?_⟩
  dsimp only
  specialize hq q
  let t:=a*(r+2^n*q)
  rw [Nat.mul_assoc (2^j),sumar,sumar,pw,pw,(alzar j x t).1,(alzar j y t).1,
    (alzar j x t).2,(alzar j y t).2]
  rw [Nat.mul_assoc (3^_),Nat.mul_assoc (3^_)] at hq
  exact ⟨hq.1,by unfold t; omega⟩

#print axioms realiza
#print axioms a_casilla

#print axioms paso
#print axioms doble
end HormigasPaso
