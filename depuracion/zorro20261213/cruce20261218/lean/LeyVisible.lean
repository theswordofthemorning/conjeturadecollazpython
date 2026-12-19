import MediaVisible

/-!
  La parte positiva de la distribución del coste es la ley del
  mínimo visitado restringida a la componente de x.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
variable {A R : ℕ → ℕ}

theorem de_mi_clase (hb : 0<b) (he : dato x y=b) : Identicos x b := by
  unfold dato cobro at he
  split at he
  · rename_i h
    obtain ⟨i,_,hi⟩ := (visto y (Lector.largo y)).1
    exact identicos_trans (certificado h) (identicos.mpr ⟨i,0,hi.trans he⟩)
  exact (hb.ne he).elim

theorem valor_visible (x : ℕ) (hb : 0<b) :
    Todas (fun y => dato x y=b) (termino (Identicos x) b) := by
  by_cases h : Identicos x b
  · rw [termino,ite_eq_left h]
    refine Longitud.acerca (exactitud x Lector.basta Lector.crece_doble) (largo b) ?_
    intro y hh
    constructor
    · intro hy
      have hm := mismo y
      rw [hy] at hm
      have hv := hh.1 (identicos_trans h (identicos_symm hm))
      rw [dato,cobro,ite_eq_left hv,hh.2,hy]
    intro hd
    unfold dato cobro at hd
    split at hd
    · exact hh.2.symm.trans hd
    exact (hb.ne hd).elim
  rw [termino,ite_eq_right h]
  have he : (fun y => dato x y=b) = fun _ => False :=
    funext fun y => propext ⟨fun e => (h (de_mi_clase hb e)).elim,False.elim⟩
  rw [he]
  exact Longitud.progresiones (M:=0) (fun _ _ => Iff.rfl)
    (by intro u r hu; simp)

def aporte (x b : ℕ) (s : Muestra) :=
  (b:ℝ)*tasa (fun y => dato x y=b) s

theorem esperado (x b : ℕ) :
    Tendsto (aporte x b) muestras (𝓝 (momento (Identicos x) b)) := by
  rcases Nat.eq_zero_or_pos b with h|h
  · have hz : aporte x 0=fun _ => 0 := by ext; simp [aporte]
    rw [h,hz,momento,Nat.cast_zero,zero_mul]
    exact tendsto_const_nhds
  exact (Longitud.uniforme.mp (valor_visible x h)).const_mul _

theorem bajo_tope (h : ∀ i : ℕ, collatz^[i] x≤B) (y : ℕ) : dato x y≤B := by
  by_cases hv : reconoce x y (Lector.largo y) (Lector.doble y)
  · obtain ⟨j,_,hj⟩ := (vale hv).2
    exact hj.trans (h _)
  rw [dato,cobro,ite_eq_right hv]
  exact Nat.zero_le _

theorem limite_peso (h : ∀ i : ℕ, collatz^[i] x≤B)
    (hb : b∉range (B+1)) : momento (Identicos x) b=0 := by
  unfold momento termino
  split
  · rename_i he
    have h0 : ¬ Bottom b := by
      intro hv
      obtain ⟨i,j,hi⟩ := identicos.mp he
      have hh := (posterior (suelo hv) j).trans_eq hi.symm
      exact hb (mem_range.mpr (Nat.lt_succ_of_le (hh.trans (h i))))
    rw [ausente h0,mul_zero]
  rw [mul_zero]

#print axioms de_mi_clase
#print axioms valor_visible
#print axioms esperado
#print axioms limite_peso
end
end Futuro
