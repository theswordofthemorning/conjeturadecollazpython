import PocasBajas

/-!
  Una vez fijadas las fechas hay muy pocas hojas bajas.
  El factor (2B+1) compensa B incluso para umbrales enormes.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}
open Real
local notation "tr" => (2^1200:ℕ)
local notation "tope" => (414854:ℕ)
local notation "bits" => (17056:ℕ)
variable {f : Ficha} {I J : Finset Ficha}

theorem angostas (h : ∀ x∈S, Bueno u B (r,e,x)) :
    S.card ≤ #{x∈S | 2^10000*B<x} + 2^10020 := by
  rw [←card_filter_add_card_filter_not (s:=S) (fun x => 2^10000*B<x)]
  apply Nat.add_le_add_left
  let g := fun x : ℕ => x%(2^10020)
  have hh (x : ℕ) (hx : x∈S.filter fun x => ¬2^10000*B<x) :
      Banda u x r e (2^10020) :=
    (h x (mem_filter.mp hx).1).2 (le_of_not_gt (mem_filter.mp hx).2)
  have ht : 2^10020=(range (2^10020)).card := (card_range _).symm
  conv_rhs => rw [ht]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact fun x hx y hy => distinta le_rfl (hh x hx) (hh y hy)

theorem protegidas (hv : Etiquetas v) (hu : u%3=2) (hh : Espacio u B)
    (h : Deficit F 2400 8434 417321 111279984) :
    ∃ r≤tope, ∃ e, ∃ S : Finset ℕ, 2^16999 ≤ S.card ∧ Grupo F S u r e ∧
      ∀ x∈S, Protegido B x r ∧ 2^10000*B<x := by
  obtain ⟨I,hI,hb,hc⟩ := bastan hv hu hh
  have he : 2^17000*((tope+1)*(2*tope+19000+1)) < 2^17041 := by decide +kernel
  obtain ⟨r,hr,e,A,hA,ha⟩ := conFicha hI (he.trans_le hc)
  let Y := {x∈A | Routed F 2400 9591 436430 x}
  have hY : Grupo F Y u r e :=
    fun x hx => ⟨(ha _ (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  have ht : ∀ x∈Y, Bueno u B (r,e,x) :=
    fun x hx => hb _ (ha _ (mem_filter.mp hx).1).1
  have hd : A.card ≤ Y.card + bad F 2400 9591 436430 2 :=
    descarte (fun x hx => (ha x hx).2) (by decide +kernel)
  let Z := {x∈Y | 2^10000*B<x}
  have ha' : 2^17000 ≤ Z.card + 2^10020 + 2^16981 :=
    hA.trans (hd.trans (Nat.add_le_add (angostas ht) (fallos h)))
  have hl : 2^16999 + 2^10020 + 2^16981 ≤ 2^17000 := by decide +kernel
  exact ⟨r,hr,e,Z,Nat.le_of_add_le_add_right (Nat.le_of_add_le_add_right (hl.trans ha')),
    fun x hx => hY x (mem_filter.mp hx).1,
    fun x hx => ⟨(ht x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩⟩

theorem seguridad (h : Salida b B 2100 u) : Espacio u B := by
  have ha := Nat.mul_le_mul_right (B+1)
    (by decide +kernel : (2:ℕ)^(2100+1228) ≤ 3^2100)
  rw [pow_add,Nat.mul_assoc] at ha
  have he := Nat.lt_of_mul_lt_mul_left (ha.trans_lt h.piso)
  have hu := (impar_parte (show 0<u by have := h.digito;omega)).2
  unfold Espacio
  calc
    _ ≤ (2^28*(B+1))*tr := Nat.mul_le_mul_right _ (by omega)
    _ = 2^1228*(B+1) := by rw [mul_right_comm,← pow_add]
    _ ≤ _ := (Nat.le_of_lt_succ he).trans hu

#print axioms angostas
#print axioms protegidas
#print axioms seguridad

end
end Ratón.Tronco
