import EncuentroFuturo

/-!
  Sólo se pagan reuniones certificadas. Cada fondo de la clase
  conserva exactamente su frecuencia como salida del programa.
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

theorem visible (h : acierta x y a d) (hb : dentro x b) :
    minimo y=b ↔ cobro x y a d=b := by
  constructor
  · intro he
    have hm := mismo y
    rw [he] at hm
    have hv := h.1 (identicos_trans hb.2 (identicos_symm hm))
    rw [cobro,ite_eq_left hv,h.2,he]
  intro ht
  unfold cobro at ht
  split at ht
  · exact h.2.symm.trans ht
  exact (hb.1.1.pos.ne ht).elim

theorem frecuencia_visible (hb : dentro x b) :
    Todas (fun y => dato x y=b) (peso b) :=
  Longitud.acerca (exactitud x Lector.basta Lector.crece_doble)
    (largo b) (fun _ h => visible h hb)

theorem cobros (datos : Datos) (hb : dentro x b) :
    ∀ᶠ s in muestras,
      s.N ≤ precio b * #{i∈range s.N | dato x (s.valor i)=b} := by
  have ht := (Longitud.uniforme.mp (frecuencia_visible hb)).const_mul (precio b:ℝ)
  have hh := ht.eventually (lt_mem_nhds (lt_of_lt_of_le
    (by norm_num : (1:ℝ)<3) (cota datos hb.1)))
  filter_upwards [hh,longitud] with s hs hp
  change 1 < (precio b:ℝ) * tasa (fun y => dato x y=b) s at hs
  rw [tasa,mide,proportion,←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hs
  let A := {i∈range s.N | dato x (s.valor i)=b}
  have he : (s.N:ℝ) < (precio b:ℝ)*A.card := by
    convert! hs using 3
    apply congrArg Finset.card
    unfold A Muestra.valor
    congr 1
  exact_mod_cast he.le

theorem varios (datos : Datos) (h : ∀ b∈S, dentro x b) :
    ∀ᶠ s in muestras, s.N*S.card ≤ 2^424738*lectura x s.M s.b s.N := by
  have ht : ∀ᶠ s in muestras, ∀ b∈S,
      s.N ≤ precio b * #{i∈range s.N | dato x (s.valor i)=b} :=
    (eventually_all_finset S).mpr (fun b hb => cobros datos (h b hb))
  filter_upwards [ht] with s hs
  have hv (i : ℕ) :
      (∑ b∈S, if dato x (s.valor i)=b then b else 0) ≤ dato x (s.valor i) := by
    let z := dato x (s.valor i)
    by_cases he : z∈S
    · rw [sum_eq_single_of_mem z he,ite_eq_left rfl]
      exact fun _ _ hy => ite_eq_right (Ne.symm hy)
    exact (sum_eq_zero (fun b hb => ite_eq_right (show z ≠ b from
      fun hu => he (hu.symm ▸ hb)))).trans_le (Nat.zero_le _)
  calc
    _ = ∑ _b∈S,s.N := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ b∈S,2^424738*(∑ i∈range s.N,if dato x (s.valor i)=b then b else 0) := by
      apply sum_le_sum
      intro b hb
      rw [←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm _ b,←Nat.mul_assoc]
      exact hs b hb
    _ ≤ _ := by
      rw [←mul_sum,sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => hv i)

#print axioms visible
#print axioms frecuencia_visible
#print axioms cobros
#print axioms varios
end
end Futuro
