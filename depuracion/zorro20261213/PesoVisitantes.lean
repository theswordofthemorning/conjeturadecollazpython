/- Coste de una discordancia para el visitante sincronizado.
   La probabilidad de impar es al menos 5/8 y el factor de riesgo es 3/5. -/
namespace PesoVisitantes

theorem distinto (x y b r : Int) (a : r%2=1) (g : x=r*y+b) :
    (x%2≠y%2 ↔ b%2=1) := by
  have t : r*y%2=y%2 := by
    rw [Int.mul_emod, a, Int.one_mul, Int.emod_emod]
  omega

-- 9/15 y 25/15 son los cocientes de los pesos respecto al actual.
theorem discordancia (p q : Nat) (h : 5*(p+q)≤8*p) :
    9*p+25*q ≤ 15*(p+q) := by omega

def T (a : Nat) := if a%2=0 then a/2 else (3*a+1)/2

def pares (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if a%2=0 then 1 else 0) + pares (T a) n

def caso (j a t : Nat) : Prop :=
  (3^j*(a+1))%256=255 ∧ a%2=0 ∧ j+pares (a/2) 7=t

instance (j a t : Nat) : Decidable (caso j a t) := by unfold caso; infer_instance

theorem primeros :
    caso 1 84 7 ∧ caso 2 198 7 ∧ caso 3 236 6 ∧ caso 4 78 6 ∧
    caso 5 196 10 ∧ caso 6 150 10 ∧ caso 7 220 10 ∧ caso 8 158 10 := by
  decide +kernel

theorem suma :
    2*(2*3^7*5^3 + 2*3^6*5^4 + 4*3^10) + 3^9*5^2 < 2*5^9 ∧
    3^7*2^5 < 5^7 ∧ 5 < 3*3 := by decide +kernel

theorem tama (A x p u N : Nat) (c : A<81*N) (t : u≤p)
    (v : 7*N≤8*p) (h : x=81*p+20) :
    5*(A+u)≤6*(x+1) := by omega

theorem ventana (h H G d : Nat) (a : H+G=h)
    (b : d≤H+G/2) (g : G≤3*d) :
    let l := min H (h-d)
    H+G/3≤l+d ∧ l+d≤h := by dsimp; omega

theorem residuos (s v t z a : Nat)
    (b : z<a*s) (d : z=v+s*t) : t<a := by
  apply Classical.byContradiction
  intro h
  have e := Nat.mul_le_mul_left s (show a≤t by omega)
  rw [Nat.mul_comm s a] at e
  omega

#print axioms distinto
#print axioms discordancia
#print axioms primeros
#print axioms suma
#print axioms tama
#print axioms ventana
#print axioms residuos
end PesoVisitantes
