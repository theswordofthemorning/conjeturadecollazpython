import CodexBMomentoSiete
import CodexBReparte

/- Codex B · Los tiempos se suman por bloques de siete entradas
   impares. En cada resto bajo, la actualización permuta los tritos
   restantes. Así se multiplican exactamente las sumas de momentos. -/
namespace CodexBInversas
open Reinicios CodexBTrazo CodexBMomentoSiete CodexBReparte Finset
variable {i j q r : ℕ}

def sig (i : ℕ) :=
  indice (i%3^7)+2^longitud (i%3^7)*(i/3^7)
def coste : ℕ → ℕ → ℕ
  | 0,_ => 0
  | s+1,i => longitud (i%3^7)+coste s (sig i)
def periodo (s : ℕ) := 3^(7*s)

theorem ancho (s : ℕ) : periodo (s+1)=3^7*periodo s := by
  rw [periodo,periodo,Nat.mul_succ,add_comm (7*s),pow_add]

theorem uno (i : ℕ) : Trazo (longitud (i%3^7)) 7 (3*sig i+2) (3*i+2) := by
  let r := i%3^7
  let q := i/3^7
  have p := pieza (show r<3^7 from Nat.mod_lt _ (by decide))
  have a := alzar (longitud r) (3*indice r+2) (3*q)
  rw [p.1,p.2] at a
  have e : i=r+3^7*q := (Nat.mod_add_div i (3^7)).symm
  have b : 3*sig i+2=3*indice r+2+2^longitud r*(3*q) := by
    unfold sig
    change 3*(indice r+2^longitud r*q)+2=_
    ring
  rw [b,show 3*i+2=3*r+2+3^7*(3*q) by omega]
  exact a

theorem camino (s i : ℕ) : ∃ j, Trazo (coste s i) (7*s) (3*j+2) (3*i+2) := by
  induction s generalizing i with
  | zero => exact ⟨i,by simp [Trazo,coste,Salidas.iterar,Reinicios.peso]⟩
  | succ s ih =>
    obtain ⟨j,t⟩ := ih (sig i)
    refine ⟨j,?_⟩
    rw [coste,add_comm,Nat.mul_succ]
    exact junta t (uno i)

theorem columna (s : ℕ) (h : r<3^7) (j : ℕ) :
    coste (s+1) (r+3^7*j)=longitud r+coste s (indice r+2^longitud r*j) := by
  rw [coste,sig,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]

theorem alza (s i t : ℕ) : coste s (i+periodo s*t)=coste s i := by
  induction s generalizing i t with
  | zero => rfl
  | succ s ih =>
    let r := i%3^7
    let q := i/3^7
    have b : r<3^7 := Nat.mod_lt _ (by decide)
    have e : i=r+3^7*q := (Nat.mod_add_div _ _).symm
    rw [ancho,show i+3^7*periodo s*t=r+3^7*(q+periodo s*t) by
      rw [mul_add,←add_assoc,←e,mul_assoc]]
    rw [columna s b,show coste (s+1) i=longitud r+coste s (indice r+2^longitud r*q)
      from (congrArg (coste (s+1)) e).trans (columna s b q)]
    rw [show indice r+2^longitud r*(q+periodo s*t)=
      indice r+2^longitud r*q+periodo s*(2^longitud r*t) by ring,ih]

noncomputable def momento (s : ℕ) := ∑ i ∈ range (periodo s), base^(coste s i)

theorem producto (s : ℕ) :
    momento (s+1) = (∑ r ∈ range (3^7), base^(longitud r))*momento s := by
  unfold momento
  rw [ancho,columnas,sum_mul]
  apply sum_congr rfl
  intro r b
  have e := permuta (fun j=>base^(coste s j))
    (fun i t=>by rw [alza]) (show 0<periodo s by unfold periodo;positivity)
    (((by decide : Nat.Coprime 3 2).pow_left (7*s)).pow_right (longitud r)) (indice r)
  rw [←e,mul_sum]
  exact sum_congr rfl (fun j _=>by rw [columna s (mem_range.mp b),pow_add])

theorem total (s : ℕ) : momento s ≤ (periodo s:ℝ)*(23/15)^s := by
  induction s with
  | zero => simp [momento,periodo,coste]
  | succ s ih =>
    rw [producto,ancho,pow_succ (23/15:ℝ)]
    push_cast
    have p : 0≤momento s := by unfold momento base;positivity
    exact (mul_le_mul base_total ih p (by positivity)).trans_eq (by ring)

end CodexBInversas
#print axioms CodexBInversas.camino
#print axioms CodexBInversas.alza
#print axioms CodexBInversas.producto
#print axioms CodexBInversas.total
