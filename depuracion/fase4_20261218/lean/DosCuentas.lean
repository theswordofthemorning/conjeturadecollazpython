import CondensarSigno

/- Identidad local para una capa, aun con criterios de puerta que dependen
   de la fecha y del prefijo. Las tres cuentas son libre y con veto de 0,1.
   u=true denota resto uno. El par que parte de resto dos llega a resto uno.
   Un terminal tiene un único sufijo binario, la palabra vacía. -/
namespace DosCuentas
open CondensarSigno

structure Cuenta where
  d : Nat
  l : Nat
  r : Nat

def dobles (c : Cuenta) := c.l+c.r-c.d
def bien (c : Cuenta) := c.l≤c.d ∧ c.r≤c.d ∧ c.d≤c.l+c.r
def leer (c : Cuenta) (f : Nat) : Nat :=
  if f=0 then c.d else if f=1 then c.l else if f=2 then c.r else 0
def mas (a b : Cuenta) : Cuenta := ⟨a.d+b.d,a.l+b.l,a.r+b.r⟩

theorem reconstruir {c : Cuenta} (h : bien c) :
    c.l+c.r-dobles c=c.d := by
  unfold dobles bien at *
  omega

-- k es el rechazo de toda la rama. p fuerza el signo 1. a y b son
-- los dos posibles vetos que se añaden tras la lectura impar.
def salida (u i k p a b : Bool) (f : Nat) :=
  if k then 3 else ahora u f p i a b
def rama (u i k p a b : Bool) (c : Cuenta) : Cuenta :=
  let v:=fun t => leer c (salida u i k p a b t)
  ⟨v 0,v 1,v 2⟩

def recibe (u i k p a b : Bool) : Bool :=
  !u && !k && !p && !(i && (a || b))

set_option maxHeartbeats 1000000 in
theorem transporte (u i k p a b : Bool) {c : Cuenta} (h : bien c) :
    bien (rama u i k p a b c) ∧
    dobles (rama u i k p a b c)=(if recibe u i k p a b then dobles c else 0) := by
  unfold bien at h
  cases u <;> cases i <;> cases k <;> cases p <;> cases a <;> cases b <;>
    simp [rama,bien,dobles,leer,salida,ahora,recibe] <;> omega

theorem sumar {a b : Cuenta} (x : bien a) (y : bien b) :
    bien (mas a b) ∧ dobles (mas a b)=dobles a+dobles b := by
  unfold bien at *
  simp only [mas,dobles]
  omega

-- A distancia n de la fecha de corte. El caso n=0 incluye la selección
-- por cualquiera de las prolongaciones que se permiten después del corte.
def cota (n : Nat) (u : Bool) : Nat :=
  if n=0 then 1 else if u then 0 else 2
def vale (n : Nat) (u : Bool) (x : Cuenta) := bien x ∧ dobles x ≤ cota n u

theorem terminal (u l r : Bool) : vale 0 u
    ⟨(l || r).toNat,l.toNat,r.toNat⟩ := by
  cases l <;> cases r <;> simp [vale,bien,dobles,cota,Bool.toNat]

theorem capa (n : Nat) (u par impar pide bajo alto : Bool)
    {x y : Cuenta} (ex : vale n (!u) x) (ey : vale n false y) :
    vale (n+1) u (mas (rama u false par pide false false x)
                        (rama u true impar pide bajo alto y)) := by
  have i:=transporte u false par pide false false ex.1
  have j:=transporte u true impar pide bajo alto ey.1
  have t:=sumar i.1 j.1
  refine ⟨t.1,?_⟩
  rw [t.2,i.2,j.2]
  have x0:=ex.2
  have y0:=ey.2
  cases u <;> cases n <;> simp [recibe,cota] at x0 y0 ⊢ <;>
    split <;> split <;> omega

-- Los saldos de una columna con dos opciones solapadas se pueden
-- calcular separando las opciones sólo de izquierda, sólo de derecha
-- y comunes. La forma sin restas de variables facilita el cotejo.
def saldo (x : Cuenta) (l r a : Nat) := x.r*(l-a)+x.l*(r-a)+x.d*a

theorem diferencia (x y : Cuenta) (l r a : Nat)
    (hd : y.d≤x.d) (hl : y.l≤x.l) (hr : y.r≤x.r) :
    saldo x l r a=saldo y l r a+saldo ⟨x.d-y.d,x.l-y.l,x.r-y.r⟩ l r a := by
  simp only [saldo,Nat.sub_mul]
  have := Nat.mul_le_mul_right a hd
  have := Nat.mul_le_mul_right (l-a) hr
  have := Nat.mul_le_mul_right (r-a) hl
  omega

#print axioms reconstruir
#print axioms transporte
#print axioms sumar
#print axioms terminal
#print axioms capa
#print axioms diferencia
end DosCuentas
