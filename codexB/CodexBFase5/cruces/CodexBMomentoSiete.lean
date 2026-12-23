import CodexBTablaSiete

/- Codex B · La reserva media se controla con una suma geométrica,
   que permite repetir el procedimiento con el mismo margen. -/
namespace CodexBMomentoSiete
open Finset CodexBCertificaSiete CodexBTablaSiete CodexBTrazo
noncomputable section
variable {l : List (ℕ × ℕ)} {j : ℕ}

def base : ℝ := 33/32
def longitud (i : ℕ) := (entrada datos i).1
def indice (i : ℕ) := (entrada datos i).2

theorem pieza {i : ℕ} (v : i<3^7) :
    Trazo (longitud i) 7 (3*indice i+2) (3*i+2) := (valor tabla v).2

theorem suma_tarifas (l : List (ℕ × ℕ)) :
    ∑ i ∈ range l.length, tarifa (entrada l i)=pesoTotal l := by
  induction l with
  | nil => simp [pesoTotal]
  | cons p ps ih =>
    rw [List.length_cons,sum_range_succ',pesoTotal,add_comm]
    simpa only [entrada,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      add_right_inj] using congrArg (fun x=>tarifa p+x) ih

theorem base_cota (h : Certificado l) :
    ∑ i ∈ range (3^7), base^(entrada l i).1 ≤ (3:ℝ)^7*(23/15) := by
  have s : ∀ i ∈ range (3^7), base^(entrada l i).1*32^18=↑(tarifa (entrada l i)) := by
    intro i v
    have b := (valor h (mem_range.mp v)).1
    let d := (entrada l i).1
    change ((33:ℝ)/32)^d*32^18=↑(33^d*32^(18-d):ℕ)
    push_cast
    nth_rw 1 [show 18=d+(18-d) by unfold d;omega]
    rw [pow_add,div_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0<(32:ℝ)^18 by norm_num)
  rw [sum_mul,sum_congr rfl s,←Nat.cast_sum,←h.1,suma_tarifas]
  have b : 15*(pesoTotal l:ℝ) ≤ 23*3^7*32^18 := by exact_mod_cast h.2.2.2
  linarith only [b]

theorem base_total : ∑ i ∈ range (3^7), base^(longitud i) ≤ (3:ℝ)^7*(23/15) :=
  base_cota tabla

end
end CodexBMomentoSiete
#print axioms CodexBMomentoSiete.pieza
#print axioms CodexBMomentoSiete.base_total
