import HormigasLectura

namespace HormigasRemate
open MascaraSaltos HormigasLectura HormigasCota HormigasPaso

def dentro (F : Tabla) (g d : Int) (h : Nat) :=
  g.natAbs≤6 ∧ -262144≤d ∧ d<262144 ∧ (F g h).testBit (d+262144).toNat=true

def serie (x : Nat) := (x &&& todos 524288) <<< 524288

theorem todos_lee (n i : Nat) : (todos n).testBit i = decide (i<n) := by
  rw [todos,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem leer_banda {x n m : Nat}
    (h : ((x &&& todos m) <<< m).testBit n = true) :
    m≤n ∧ n-m<m ∧ x.testBit (n-m)=true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true,
    todos_lee,decide_eq_true_eq,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem lee_serie {x n : Nat} {z : Int}
    (h : (serie x).testBit n=true) (hn : (n:Int)=786432+z) :
    -262144≤z ∧ z<262144 ∧ x.testBit (z+262144).toNat=true := by
  obtain ⟨a,b,c⟩:=leer_banda (x:=x) (n:=n) (m:=524288) h
  rw [show (z+262144).toNat=n-524288 by omega]
  exact ⟨by omega,by omega,c⟩

def origen (F : Tabla) (g : Int) (h r : Nat) :=
  extraer 2 18 (F g (h+1) >>> r) &&& todos 262144

def destino (F : Tabla) (g : Int) (h r i : Nat) :=
  let b:=otro r i
  let w:=nivel g i b
  let a : Nat := 3^exponente g i b
  let c:=constante g r i b
  let u:=786432+c-(a:Int)*131072
  if w.natAbs≤6 ∧ 0≤u then
    extraer a 18 (serie (F w h) >>> u.toNat)
  else 0

def verificar (F : Tabla) (g : Int) (h r : Nat) :=
  contiene (origen F g h r) (destino F g h r 0 ||| destino F g h r 1)

theorem en_origen {F : Tabla} {g d : Int} {h r j : Nat}
    (hd : d = r+2*((j:Int)-131072)) (hj : j<262144)
    (h0 : dentro F g d (h+1)) : (origen F g h r).testBit j=true := by
  rw [origen,Nat.testBit_and,todos_bit hj,extraer_lee (by decide)
    (show j<2^18 from hj),Nat.testBit_shiftRight]
  rw [show r+2*j=(d+262144).toNat by omega,h0.2.2.2]
  rfl

theorem al_destino {F : Tabla} {g d : Int} {h r j i : Nat} (_hi : i<2)
    (hd : d = r+2*((j:Int)-131072)) (hj : j<262144)
    (p : (destino F g h r i).testBit j=true) :
    dentro F (altura g d i) (cambio g d i) h := by
  have y : otro d i=otro r i := by unfold otro; omega
  unfold altura cambio
  rw [y,hd,desplazamiento]
  unfold destino at p
  dsimp only at p
  split at p
  · rename_i f
    rw [extraer_lee (by exact Nat.pow_pos (by decide)) (show j<2^18 from hj),
        Nat.testBit_shiftRight] at p
    refine ⟨f.1,lee_serie p ?_⟩
    rw [Int.natCast_add,Int.toNat_of_nonneg f.2,Int.natCast_mul, P]
    grind
  · simp at p

def cubierto (x b : Nat) :=
  contiene (todos (2*b+1) <<< (262144-b)) x

theorem usar_cubierto {F : Tabla} {g d : Int} {h b : Nat} (hg : g.natAbs≤6)
    (hb : b<262144) (hd : d.natAbs≤b) (p : cubierto (F g h) b=true) :
    dentro F g d h := by
  refine ⟨hg,by omega,by omega,incluido p ?_⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,todos_bit (by omega)⟩

def corto (n : Nat) := [1,1,2,4,6,10,17,27,44,70,113,182,293].getD n 0

def previo (F : Tabla) (g : Int) : Prop :=
  F g 0 = (if g=0 then 1 <<< 262144 else 0) ∧
  ∀ h < 23, ∀ r < 2, verificar F g h r = true

def Ultimo (F : Tabla) : Prop :=
  ∀ g : Int, g.natAbs≤6 → previo F g

theorem remata {F : Tabla} (a : Ultimo F) {g d : Int} {h : Nat} (hh : h≤23)
    (p : dentro F g d h) : Fuerza h g d := by
  induction h generalizing g d with
  | zero =>
    have e := p.2.2.2
    rw [(a g p.1).1] at e
    split at e
    · rename_i f
      rw [Nat.testBit_shiftLeft,Nat.testBit_eq_decide_div_mod_eq,
          Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e
      have t : (d+262144).toNat-262144=0 := by
        by_cases b : (d+262144).toNat-262144=0
        · exact b
        have v := Nat.pow_le_pow_right (by decide : 0<2)
          (show 1≤(d+262144).toNat-262144 by omega)
        rw [Nat.div_eq_of_lt (by omega : 1<2^((d+262144).toNat-262144))] at e
        omega
      have := p.2.1
      rw [f,show d=0 by omega]
      exact Fuerza.fin
    · simp at e
  | succ h ih =>
    let j:=((d+262144)/2).toNat
    let r:=(d%2).toNat
    have e : d = r+2*((j:Int)-131072) := by
      have := p.2.1
      unfold j r
      omega
    have b : j<262144 := by have := p.2.2.1; unfold j; omega
    have s:=(a g p.1).2 h (by omega) r (by unfold r; omega)
    have u:=incluido s (en_origen e b p)
    rw [Nat.testBit_or,Bool.or_eq_true] at u
    rcases u with u|u
    · exact Fuerza.sigue (i:=0) (by decide) (ih (by omega) (al_destino (by decide) e b u))
    · exact Fuerza.sigue (i:=1) (by decide) (ih (by omega) (al_destino (by decide) e b u))

theorem basta {F : Tabla} (a : Ultimo F)
    (e : ∀ g : Int, g.natAbs≤6 →
      cubierto (F g 23) (123000/3^((6-g.natAbs)/2))=true) : Remate := by
  intro g d hg hd
  have h : 0<3^((6-g.natAbs)/2) := Nat.pow_pos (by decide)
  refine remata a (by decide) (usar_cubierto hg ?_ ?_ (e g hg))
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  · exact (Nat.le_div_iff_mul_le h).mpr (by rw [Nat.mul_comm]; exact hd)

theorem pocos {F : Tabla} (a : Ultimo F)
    (e : ∀ n<13, cubierto (F 0 (n+10)) (corto n) = true) : Cortos := by
  have k : ∀ n<13, corto n < 262144 ∧ 32^n < 3^n*(corto n+1)^5 := by decide +kernel
  intro n d hn hd
  specialize k n hn
  refine remata a (by omega) (usar_cubierto (by decide) k.1 ?_ (e n hn))
  by_cases u : d.natAbs ≤ corto n
  · exact u
  have f := Nat.mul_le_mul_left (3^n)
    (Nat.pow_le_pow_left (show corto n+1 ≤ d.natAbs by omega) 5)
  omega

#print axioms basta
#print axioms pocos
end HormigasRemate
