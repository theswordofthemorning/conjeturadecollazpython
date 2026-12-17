/- Cuándo es necesaria una corrección por pérdida por encima de X,
   y cómo se ordenan las pérdidas de la tercera familia. -/
import CortePrecio
namespace RangoPrecio
open VecinasPrefijo TerminalesHuella MinimosTecho SaltoMinimo
open DosPrecios TercerPrecio CortePrecio
variable {n k m y X M : Nat}

def Tercera (n m : Nat) := ¬Terminal (18*n+13) ∧
    ∃ k, 9*k+1=8*n ∧ Buena k ∧ m=16*k+11

theorem exterior (h : 9*M≤16*X+8) (g : 24*n+17≤M) (u : X<m) :
    Pierde (24*n+16) m ↔ Caso n m := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro f
    have := (fuera p f).1
    omega
  exact fun c => (entra c).1

theorem ventana : Tercera n m ↔ Pierde (24*n+16) m ∧
    27*m<16*(24*n+17) ∧ 13*(24*n+17)<23*m := by
  constructor
  · intro t
    have d := corte.mp (Or.inr (Or.inr t) : Caso n m)
    obtain ⟨_,k,e,_,rfl⟩ := t
    exact ⟨d.1,by omega,d.2⟩
  rintro ⟨p,u,v⟩
  rcases corte.mpr ⟨p,v⟩ with ⟨_,rfl⟩|⟨_,_,rfl⟩|d
  · omega
  · omega
  · exact d

theorem orden (p : Tercera n m) (q : Tercera k y) :
    (24*n+17)*y≤(24*k+17)*m ↔ y≤m := by
  obtain ⟨t,i,e,u,rfl⟩ := p
  obtain ⟨v,j,f,a,rfl⟩ := q
  have h := congrArg (fun z => z*(16*j+11)) (tercera t e u).2
  have g := congrArg (fun z => z*(16*i+11)) (tercera v f a).2
  rw [Nat.mul_assoc 16,Nat.add_mul (27*(16*i+11)) 23,Nat.mul_assoc 27] at h
  rw [Nat.mul_assoc 16,Nat.add_mul (27*(16*j+11)) 23,Nat.mul_assoc 27] at g
  rw [Nat.mul_comm (16*j+11) (16*i+11)] at g
  omega

end RangoPrecio
#print axioms RangoPrecio.exterior
#print axioms RangoPrecio.ventana
#print axioms RangoPrecio.orden
