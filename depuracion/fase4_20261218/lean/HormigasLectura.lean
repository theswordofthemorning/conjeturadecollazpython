import HormigasCota
import MascaraSaltos

namespace HormigasLectura
open HormigasPaso HormigasCota MascaraSaltos
abbrev Tabla := Int → Nat → Nat

def todos (n : Nat) := (1 <<< n)-1
def contiene (x y : Nat) := (x &&& y) == x

theorem incluido {x y i : Nat} (h : contiene x y = true) (b : x.testBit i = true) :
    y.testBit i = true := by
  have e:=congrArg (fun u : Nat => u.testBit i) (eq_of_beq h)
  simpa [Nat.testBit_and,b] using e

theorem todos_bit {n i : Nat} (hi : i<n) : (todos n).testBit i = true := by
  simp [todos,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]

def repetida (n x : Nat) :=
  let a:=x &&& todos n
  a ||| (a <<< n)

theorem repetir {i n : Nat} (hi : i<2*n) (x : Nat) :
    (repetida n x).testBit i = x.testBit (i%n) := by
  simp only [repetida,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft]
  by_cases b : i<n
  · simp [todos_bit b,show ¬i≥n by omega,Nat.mod_eq_of_lt b]
  · have h := show n≤i by omega
    have p : (todos n).testBit i = false := by
      simp [todos,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,b]
    simp [p,h,todos_bit (show i-n<n by omega),Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (show i-n<n by omega)]

def indice (x : Int) := (x%131072).toNat
theorem chico (x : Int) : indice x < 131072 := by unfold indice; omega

def rotar (x a : Nat) (c : Int) : Nat :=
  extraer a 17 (repetida 262144 (repetida 131072 x) >>> indice c)

theorem lectura {a : Nat} (ha : 1≤a) (hb : a≤3) (x : Nat) (c u : Int) :
    (rotar x a c).testBit (indice u) = x.testBit (indice (c+(a:Int)*u)) := by
  have h:=chico u
  have b:=Nat.mul_le_mul_right (indice u) hb
  have p : indice c + a*indice u < 2*262144 := by have:=chico c; omega
  rw [rotar,extraer_lee ha (show indice u < 2^17 from h),
      Nat.testBit_shiftRight,repetir p,repetir (show _ < 2*131072 from
        Nat.mod_lt _ (by decide : 0<262144)),
      Nat.mod_mod_of_dvd _ (by decide : 131072 ∣ 262144)]
  congr 1
  have e : (a:Int)*u = (a:Int)*(u%131072) + 131072*((a:Int)*(u/131072)) := by
    have := Int.emod_add_mul_ediv u 131072
    grind
  unfold indice
  rw [e]
  have a' : ↑((c%131072).toNat + a*(u%131072).toNat : Nat) =
      c%131072 + (a:Int)*(u%131072) := by
    rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
  have ee := Int.natCast_emod ((c%131072).toNat+a*(u%131072).toNat) 131072
  rw [a'] at ee
  omega

def vigente (F : Tabla) (g d : Int) (t : Nat) :=
  g.natAbs≤6 ∧ t≤24 ∧ (F g t).testBit (indice d) = true

def dar (t i b : Nat) := min 24 (t+2-5*(i+b))

def rama (F : Tabla) (g : Int) (t r i : Nat) :=
  let b:=otro r i
  let h:=nivel g i b
  if h.natAbs≤6 ∧ 5*(i+b)≤t+2 then
    rotar (F h (dar t i b)) (3^exponente g i b) (constante g r i b)
  else 0

def prueba (F : Tabla) (g : Int) (t r : Nat) : Bool :=
  contiene (rotar (F g t) 2 r &&& todos 131072) (rama F g t r 0 ||| rama F g t r 1)

theorem rama_lee {F : Tabla} {g : Int} {t r i : Nat} (hi : i<2) (u : Int)
    (h : (rama F g t r i).testBit (indice u) = true) :
    let d:=(r:Int)+2*u
    ∃ z, vigente F (altura g d i) (cambio g d i) z ∧ z+5*(i+otro d i)≤t+2 := by
  have e : otro ((r:Int)+2*u) i = otro r i := by unfold otro; omega
  dsimp only [altura,cambio]
  rw [e,desplazamiento]
  unfold rama at h
  dsimp only at h
  split at h
  · rename_i a
    have b := (niveles g i (otro r i) hi (by unfold otro; omega)).1
    rw [lectura (Nat.pow_pos (by decide)) (by
        simpa using Nat.pow_le_pow_right (by decide : 0<3) b)] at h
    exact ⟨dar t i (otro r i),⟨a.1,by unfold dar; omega,h⟩,by unfold dar; omega⟩
  · simp at h

def Certifica (F : Tabla) : Prop :=
  contiene (todos 131072) (F 0 20) = true ∧
  ∀ g : Int, g.natAbs≤6 → ∀ t<25, ∀ r<2, prueba F g t r = true

theorem potencial {F : Tabla} (c : Certifica F) : Potencial (vigente F) where
  entrada d := ⟨by decide,by decide,incluido c.1 (todos_bit (chico d))⟩
  limites h := ⟨h.1,h.2.1⟩
  regla := by
    intro g d t h
    let r:=(d%2).toNat
    let u:=d/2
    have d' : (r:Int)+2*u=d := by unfold r u; omega
    have a := c.2 g h.1 t (by have:=h.2.1; omega) r (by unfold r; omega)
    have b : ((rotar (F g t) 2 r) &&& todos 131072).testBit (indice u) = true := by
      rw [Nat.testBit_and,lectura (by decide) (by decide),todos_bit (chico u)]
      change (Nat.testBit _ (indice (↑r+2*u)) && true)=true
      rw [d',h.2.2]; rfl
    have v:=incluido a b
    rw [Nat.testBit_or,Bool.or_eq_true] at v
    rcases v with v|v
    · refine ⟨0,by decide,?_⟩
      simpa only [d'] using rama_lee (i:=0) (by decide) u v
    · refine ⟨1,by decide,?_⟩
      simpa only [d'] using rama_lee (i:=1) (by decide) u v

#print axioms potencial
end HormigasLectura
