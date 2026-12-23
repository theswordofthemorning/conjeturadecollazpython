import CodexBDireccionPar

/- Codex B · Cada forma reducida que admite rectas de V tiene
   una última recta de V. Se llega a ella deshaciendo una o dos
   divisiones desde la forma. -/
namespace CodexBUveDeForma
open Salidas Reinicios IgualdadIdentitaria CodexBVertice CodexBDireccionPar
open CodexBPendientesImpares CodexBFormaReducida
attribute [local irreducible] T iterar peso camino
variable {x y a b z A d e n : ℕ}

def RectaV (x A : ℕ) := EsV x ∧ 6∣A
def freno (z : ℕ) := if z%3=2 then 1 else 2
def Admite (x a d : ℕ) :=
  (forma d x a).1%3≠0 ∧ 3∣(forma d x a).2 ∧ freno (forma d x a).1≤d
def nombre (z A : ℕ) := (2^freno z*z,2^freno z*A)

theorem esV (h : z%3≠0) (g : 3∣A) :
    RectaV (nombre z A).1 (nombre z A).2 := by
  unfold RectaV EsV nombre freno
  split <;> simp only [pow_one,show (2:ℕ)^2=4 by rfl] <;> omega

theorem trito (h : x%3≠0) (d : ℕ) : iterar d x%3≠0 := by
  induction d with
  | zero => rw [iterar];exact h
  | succ d ih =>
    rw [CodexBVisita.paso,T]
    split <;> omega

theorem admite (p : Odd a) (h : RectaV x (2^d*a)) : Admite x a d := by
  obtain ⟨u,t⟩ := h
  unfold EsV at u
  have l : 0<d := by
    by_contra! g
    rw [show d=0 by omega,pow_zero,one_mul] at t
    have := Nat.odd_iff.mp p;omega
  have q : 3∣a := ((by decide : Nat.Coprime 3 2).pow_right d).dvd_of_dvd_mul_left
    (dvd_trans (by decide : 3∣6) t)
  refine ⟨trito (by omega : x%3≠0) d,dvd_mul_of_dvd_right q _,?_⟩
  change freno (iterar d x)≤d
  unfold freno
  by_cases v : d=1
  · rw [v,iterar,iterar,T,ite_eq_left (show x%2=0 by omega)]
    split <;> omega
  split <;> omega

theorem normal (z A : ℕ) :
    forma (freno z) (2^freno z*z) A= (z,A) := by
  unfold freno
  split
  · rw [forma,iterar,iterar,peso,peso,T,ite_eq_left (by omega),
      show 2^1*z%2=0 by omega]
    simp
  have g : T (2^2*z)=2*z := by rw [T,ite_eq_left (by omega)];omega
  rw [forma,iterar,peso,g,iterar,iterar,peso,peso,T,ite_eq_left (by omega),
    show 2^2*z%2=0 by omega,show 2*z%2=0 by omega]
  simp

theorem dos_antes (g : camino (n+1) x=2*z) (s : z%3=1) :
    camino n x=4*z := by
  rw [camino_mas_uno] at g
  rcases Nat.mod_two_eq_zero_or_one (camino n x) with t|t
  · rw [paso_par t] at g;omega
  rw [paso_impar t] at g;omega

theorem ultimo (h : Admite x a d) (n : ℕ) :
    camino (d+peso d x-freno (iterar d x)) (x+2^d*a*n) =
    2^freno (iterar d x)*(iterar d x+3^peso d x*a*n) := by
  simp only [Admite,forma] at h
  cases d with
  | zero => unfold freno at h;split at h <;> omega
  | succ d =>
    have s := anterior (x+2^(d+1)*a*n) d
    rw [mul_assoc,(alzar _ _ _).2,(alzar _ _ _).1,←mul_assoc (3^_),←mul_assoc (2^_)] at s
    unfold freno at *
    split
    · rw [pow_one,show d+1+peso (d+1) x-1=d+peso (d+1) x by omega]
      exact s
    rename_i l
    have u := h.2.2
    rw [ite_eq_right l] at u
    have b : 3∣3^peso (d+1) x*a*n := dvd_mul_of_dvd_left h.2.1 _
    apply dos_antes
    · rw [show d+1+peso (d+1) x-2+1=d+peso (d+1) x by omega];exact s
    omega

end CodexBUveDeForma
#print axioms CodexBUveDeForma.esV
#print axioms CodexBUveDeForma.admite
#print axioms CodexBUveDeForma.normal
#print axioms CodexBUveDeForma.dos_antes
#print axioms CodexBUveDeForma.ultimo

