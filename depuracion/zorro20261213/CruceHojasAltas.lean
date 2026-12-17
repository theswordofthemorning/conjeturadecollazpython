/- En las nueve filas distintas de R, el resto de la hoja módulo
   243 determina la fila y el valor de la hoja recupera el origen. -/
import HojasAltasDos
namespace CruceHojasAltas
open HojasAltasDos
variable {p q t H x : Nat}

def Clase (p H : Nat) :=
  (1≤H ∧ p%27=12) ∨ (2≤H ∧ (p%81=8 ∨ p%81=14))

def leer (t : Nat) :=
  if t%243=76 then (4*t-1)/3 else
  if t%243=175 then (8*t-5)/9 else
  if t%243=10 then (32*t-23)/27 else
  if t%243=202 then (16*t-19)/27 else
  if t%243=91 then (64*t-73)/81 else
  if t%243=190 then (256*t-283)/243 else
  if t%243=82 then (1024*t-1105)/729 else
  if t%243=40 then (32*t-11)/27 else
  if t%243=222 then (32*t-3)/27 else
  0

theorem modular {d t b c : Nat} (m : Nat) (v : m*d%243=1)
    (e : d*t=243*c+b) : t%243=m*b%243 := by
  calc
    _ = (m*d*t)%243 := by rw [Nat.mul_mod (m*d),v,Nat.one_mul,Nat.mod_mod]
    _ = _ := by
      rw [Nat.mul_assoc,e,Nat.mul_add,Nat.mul_left_comm m 243]
      omega

set_option maxHeartbeats 500000 in
theorem recuperar (w : Forma H (81*p+20) t) (o : t≠54*p+13) :
    leer t=81*p+20 := by
  rcases w with y|y|⟨_,y|y⟩|⟨_,y|y|y|y|y|y⟩
  · omega
  · have h : t%243=76 := modular (d:=4) (c:=1*p) (b:=61)
      61 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=175 := modular (d:=8) (c:=3*p) (b:=185)
      152 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=10 := modular (d:=32) (c:=9*p) (b:=563)
      38 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=202 := modular (d:=16) (c:=9*p) (b:=559)
      76 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=91 := modular (d:=64) (c:=27*p) (b:=1693)
      19 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=190 := modular (d:=256) (c:=81*p) (b:=5143)
      187 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=82 := modular (d:=1024) (c:=243*p) (b:=15685)
      229 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=40 := modular (d:=32) (c:=9*p) (b:=551)
      38 (by decide) (by omega)
    simp [leer,h]
    omega
  · have h : t%243=222 := modular (d:=32) (c:=9*p) (b:=543)
      38 (by decide) (by omega)
    simp [leer,h]
    omega

theorem toca (y : Forma H (81*q+20) (54*p+13)) (g : q<p) : Clase p H := by
  rcases y with a|a|⟨h,a|a⟩|⟨h,a|a|a|a|a|a⟩
  all_goals first | omega | skip
  · have l : 16*p=27*q+3 := by omega
    exact Or.inl ⟨h,by omega⟩
  · have l : 32*p=81*q+13 := by omega
    exact Or.inr ⟨h,Or.inl (by omega)⟩
  · have l : 64*p=81*q+5 := by omega
    exact Or.inr ⟨h,Or.inr (by omega)⟩

theorem cruce (v : Forma H (81*p+20) t) (w : Forma H (81*q+20) t)
    (b : 54*p+13≤t) (g : q<p) : Clase p H := by
  by_cases o : t=54*p+13
  · rw [o] at w
    exact toca w g
  have := (recuperar v o).symm.trans (recuperar w (by omega))
  omega

theorem izquierda (w : Forma H (9*q+2) t) (b : 54*p+13≤t) (g : q≤p) : False := by
  rcases w with y|y|⟨_,y|y⟩|⟨_,y|y|y|y|y|y⟩ <;> omega

end CruceHojasAltas
#print axioms CruceHojasAltas.recuperar
#print axioms CruceHojasAltas.cruce
#print axioms CruceHojasAltas.izquierda
