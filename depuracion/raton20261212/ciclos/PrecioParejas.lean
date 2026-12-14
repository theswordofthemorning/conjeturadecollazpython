/- Certificado aritmético para recorridos con hasta 2P diferencias.
   Dos tramos consecutivos no pueden tener ambos peso h. -/
import CotasUniformes
namespace Camaleonas

def escalaPeso (g : ℕ) := 200*g
def maximoPeso (g : ℕ) := 317*g
def razonPeso (g p : ℕ) := max (escalaPeso g) (317*p)
def basePeso (g : ℕ) := if g<128 then 631*g/1000 else 81
def topePeso (g d : ℕ) := min (maximoPeso g) (razonPeso g (basePeso g+d))
def segundoPeso (g : ℕ) :=
  if g<128 then razonPeso g (g-1) else maximoPeso g

def radioPeso (P i : ℕ) := min i (2*P-i)
def primeraPeso (P g i : ℕ) := topePeso g (radioPeso P i)
def parejaPeso (P g i : ℕ) := min (primeraPeso P g i*primeraPeso P g (i+1))
  (maximoPeso g*segundoPeso g)

def precioParejas (P g : ℕ) : ℕ → ℕ
  | 0 => 1000
  | k+1 =>
    let i := 2*P-2*(k+1)
    let e := escalaPeso g
    1000 + (1000*primeraPeso P g i*e+parejaPeso P g i*precioParejas P g k+(e*e-1))/(e*e)


def maximoDesplazamiento (g : ℕ) := if g<128 then g else 5264

def descartaPeso (P g : ℕ) : Bool :=
  let h := maximoDesplazamiento g
  let coste := precioParejas P g P
  decide ((1185+2*h+1)*coste < 1000*2^65 ∧ (80+2*h+1)*coste < 1000*umbralLargo)

def candidatosPeso (P : ℕ) :=
  ((List.range 128).map (fun i => i+1)).filter (fun g => !descartaPeso P g)

theorem si_descarta {P h : ℕ} (ht : h≤5264) (hd : descartaPeso P (min h 128)=true) :
    (1185+2*h+1)*precioParejas P (min h 128) P < 1000*2^65 ∧
    (80+2*h+1)*precioParejas P (min h 128) P < 1000*umbralLargo := by
  have hh : h≤maximoDesplazamiento (min h 128) := by
    unfold maximoDesplazamiento
    split <;> omega
  unfold descartaPeso at hd
  dsimp only at hd
  have he := of_decide_eq_true hd
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) he.1,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) he.2⟩

#print axioms si_descarta
end Camaleonas
