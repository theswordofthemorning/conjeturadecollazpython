import CodexBAlgoritmoPrecio

/- Codex B · Al completar una racha impar antes de 2^(k+1)−1
   la cima siempre queda estrictamente por debajo de 3^k. -/
namespace CodexBFranja
open Salidas CodexBCima CodexBPrimerExceso CodexBArbolCima
variable {x y z j k b P : ℕ}

def Franja (k P : ℕ) := 2^k≤P ∧ P<3^k ∧ P%6=2
def Fisico (P x : ℕ) := Lider (P-1) P x
def Precio (P x : ℕ) := ∃ i, CodexBLecturaCima.Izquierda (P-1) i x

theorem pariente (s : Sube x y) :
    ∃ d u, x+1=2^d*u ∧ y+1=3^d*u := by
  induction s with
  | aqui x => exact ⟨0,x+1,by simp,by simp⟩
  | @mas x y p _ ih =>
    obtain ⟨d,u,q,r⟩ := ih
    have f : 2*(T x+1)=3*(x+1) := by unfold T;split <;> omega
    have h : 3∣2^d*u := by rw [←q];omega
    obtain ⟨v,t⟩ := ((show Nat.Coprime 3 2 by decide).pow_right d).dvd_of_dvd_mul_left h
    rw [t,mul_left_comm] at q
    rw [t,mul_left_comm] at r
    refine ⟨d+1,v,?_,?_⟩
    · rw [pow_succ',mul_assoc];omega
    rw [pow_succ',mul_assoc,r]

theorem dos (k : ℕ) : 2^(k+1)≤3^k+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have : 0<3^k := by positivity
    rw [pow_succ 2 (k+1),pow_succ 3]
    omega

theorem tope (s : Sube x y) (h : x+1<2^(k+1)) : y<3^k := by
  obtain ⟨d,u,a,c⟩ := pariente s
  have p : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<2^d*u)
  have r : d≤k := by
    by_contra! g
    have v := Nat.pow_le_pow_right (by decide : 0<2) g
    have w := Nat.le_mul_of_pos_right (2^d) p
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [a,add_assoc,pow_add] at h
  have l := Nat.lt_of_mul_lt_mul_left h
  have g := dos m
  have f := Nat.mul_le_mul_left (3^d) (by omega : u≤3^m)
  rw [pow_add]
  omega

theorem cima_alta (h : x%2=1) (s : Sube x y) (p : y%2=0) :
    y%6=2 := by
  rcases ultimo s with rfl|⟨a,_,v,m⟩
  · omega
  have := (crece v).2
  omega

theorem sale (s : Sube x (b+1)) : Zona b x := by
  generalize h : b+1=y at s
  induction s with
  | aqui => rw [←h];exact Sale.fuera (by omega)
  | @mas x y p r ih =>
    have u := orden r
    have q := (crece p).1
    exact Sale.dentro (by omega) (ih h)

end CodexBFranja

#print axioms CodexBFranja.pariente
#print axioms CodexBFranja.tope
#print axioms CodexBFranja.cima_alta
#print axioms CodexBFranja.sale
