import Diadica

/- Si una alineación cae en la banda de partida, el precio completo
   se transporta a esa banda sin cargar dos veces el corte. -/
namespace CorteComun
open Salidas Reinicios PrecioLibre BandasLibres

theorem alinear {j w n q d E p h l r x y : Nat}
    (t : d+E=l+n) (b : p+h=r+q) :
    precio (j+n) (w+q) (d+E) p x y ↔ precio j (w+h) l r x y := by
  rw [t,←precio_mas (m:=0) (b:=h)]
  simp only [Nat.add_zero]
  rw [b, Nat.add_right_comm w, precio_mas]

theorem recuperar {j w u n q d E h l x y Z : Nat}
    (t : d+E=l+n) (b : peso d y+h=peso l y+q)
    (c : precio (j+n) (w+q) (d+E) (peso d y) x y)
    (a : peso d y≤w+q+u)
    (r : banda h Z (iterar l y)) :
    ¬BandasLibres.libre j w u x Z := by
  exact fun g=>g _ _ r ⟨l,y,rfl,by omega,(alinear t b).mp c⟩

theorem extremo {d E p q y r : Nat}
    (a : peso d y=p+q) (b : peso (d+E) y=r) : p+q≤r := by
  rw [IntervaloVisita.suma,a] at b
  omega

/- Coste de las posibles continuaciones, sin suponer que sus
   congruencias ternarias son disjuntas. -/
theorem largo {p f B J ν : Nat}
    (r : 2^f*2^ν≤3^p*(2^J*3^B)) :
    (2^ν)^2*(2^f)^2 ≤ (2^J*3^B)^2*3^p*3^p := by
  have a:=Nat.pow_le_pow_left r 2
  rw [Nat.mul_pow (2^f),Nat.mul_pow (3^p),Nat.mul_comm ((2^f)^2),
      Nat.pow_two (3^p),Nat.mul_comm (3^p*3^p)] at a
  rw [Nat.mul_assoc]
  exact a

def aditivo (l z : Nat) := 2^l*iterar l z-3^peso l z*z

theorem formula (l z : Nat) : 2^l*iterar l z=3^peso l z*z+aditivo l z := by
  exact (Nat.add_sub_of_le (GiroMinimo.piso l z)).symm

theorem juntar (l m z : Nat) :
    aditivo (l+m) z=3^peso m (iterar l z)*aditivo l z+2^l*aditivo m (iterar l z) := by
  have r:=formula (l+m) z
  rw [sumar,IntervaloVisita.suma,Nat.pow_add,Nat.pow_add, Nat.mul_assoc (2^l),
      formula m, Nat.mul_add,
      Nat.mul_left_comm (2^l),formula l,Nat.mul_add,
      Nat.add_assoc,←Nat.mul_assoc (3^peso m _),Nat.mul_comm (3^peso m _)] at r
  exact (Nat.add_left_cancel r).symm

theorem bit_antes (l z : Nat) :
    aditivo (l+1) z=2*aditivo l (T z)+(z%2)*3^peso l (T z) := by
  have u : aditivo 1 z=z%2 := by
    unfold aditivo
    simp only [peso,iterar,Nat.add_zero,Nat.pow_one]
    rcases Nat.mod_two_eq_zero_or_one z with h|h <;>
      rw [h] <;> simp [T,h] <;> omega
  rw [Nat.add_comm l,juntar,u,Nat.pow_one, Nat.add_comm, Nat.mul_comm (3^_)]
  rfl

def lineal (a b : Nat) (L : List Nat) := L.map fun x=>a*x+b

def cuadrados (L : List Nat) := (L.map fun x=>x^2).sum

theorem segundo (a b : Nat) (L : List Nat) :
    cuadrados (lineal a b L) = a^2*cuadrados L+2*a*b*L.sum+b^2*L.length := by
  induction L with
  | nil => simp [cuadrados,lineal]
  | cons x L ih =>
    have eq : (a*x+b)^2=a^2*x^2+2*a*b*x+b^2 := by
      rw [Nat.pow_two (a*x+b), Nat.add_mul,Nat.mul_add,
          Nat.mul_add b, Nat.mul_comm b (a*x),←Nat.pow_two,
          Nat.mul_pow, Nat.pow_two b]
      have t : 2*a*b*x=a*x*b+a*x*b := by
        rw [show 2*a*b*x=2*(a*x*b) by ac_rfl,Nat.two_mul]
      rw [t]
      omega
    change (a*x+b)^2+cuadrados (lineal a b L) =
      a^2*(x^2+cuadrados L)+2*a*b*(x+L.sum)+b^2*(L.length+1)
    rw [ih,eq,Nat.mul_add,Nat.mul_add (2*a*b),Nat.mul_add (b^2),Nat.mul_one]
    omega

#print axioms recuperar
#print axioms extremo
#print axioms largo
#print axioms juntar
#print axioms bit_antes
#print axioms segundo
end CorteComun
