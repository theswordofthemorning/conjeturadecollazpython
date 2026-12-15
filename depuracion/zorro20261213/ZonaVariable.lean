/- Alinear cantidades de impares, no tiempos. El cociente R=2^k
   y el entero D describen al visitante por Y+2D+1=R(X+3). -/
import RamaImpar
namespace RamaImpar
set_option maxHeartbeats 3000000

def suelo (r : Nat) := if r=0 then 2 else if r=1 then 5 else 7

structure Zona (r R D : Nat) : Prop where
  grande : 2≤R
  par : R%2=0
  piso : 2≤D
  bajo : suelo r*R≤11*D
  alto : 3*D<4*R
  mismo : D=R → R=2
  borde : 4*D=5*R → R=4
  ocho : R=8 → D≠2
  ochoUno : 1≤r → R=8 → D≠4
  doble : 2≤r → R=16 → D≠11

theorem entraZona {b d D : Nat} (l : d=1 ∨ d=2)
    (v : 3*D+1=3*(2*2^b)+2^b*d) : Zona 2 (2*2^b) D := by
  have p := Nat.two_pow_pos b
  rcases l with rfl|rfl <;> constructor <;> (try simp [suelo]) <;> omega

theorem imparFactor {b x : Nat} (h : (2^b*x)%2=1) : 2^b=1 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    omega

theorem cuatroFactor {b x : Nat} (o : x%2=1) (h : 2^b*x=4) : 2^b=4 := by
  cases b with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at h; omega
  | succ b =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    cases b with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at h; omega
    | succ b =>
      rw [Nat.pow_succ',Nat.mul_assoc] at h
      have := imparFactor (show (2^b*x)%2=1 by omega)
      rw [Nat.pow_succ',Nat.pow_succ',this]

theorem dobleFactor {b x : Nat} (h : 2^b*x=34) (o : x%2=1) : 2^b=2 := by
  cases b with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at h; omega
  | succ b =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    rw [Nat.pow_succ',imparFactor (show (2^b*x)%2=1 by omega)]

theorem estrecha {r R D : Nat} (z : Zona r R D) : 8*D+4≤11*R := by
  have := z.alto
  have := z.grande
  omega

theorem sueloSiempre {r R D : Nat} (z : Zona r R D) : 2*R≤11*D := by
  have h := z.bajo
  unfold suelo at h
  split at h
  · omega
  · split at h <;> omega

#print axioms entraZona
#print axioms estrecha
end RamaImpar
