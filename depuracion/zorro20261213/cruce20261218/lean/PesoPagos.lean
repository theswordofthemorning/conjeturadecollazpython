import Pagos
import NaturalMinimo

/-!
  El intercambio de las dos sumas funciona aun cuando un mismo
  origen visite muchos objetivos. Cada objetivo se cuenta una vez.
-/
namespace Encuentros
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
variable {a b c d e i j k m n x y z B D H K M N T : ℕ} {S U : Finset ℕ}
open Filter Topology CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage
open Ratón.Tronco Longitud Power
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1000000

def tarifa : ℕ := 2^424738*22

theorem arranque : Monotone techoC := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
theorem costo : Monotone costeC := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

theorem junta (S U : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ b∈S, N≤K*b*#{i∈U | b∈ruta (f i) (Lector.largo (f i))}) :
    N*S.card≤K*∑ i∈U,paga S (f i) := by
  unfold paga
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ _b∈S,N := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      rw [←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm _ b,←Nat.mul_assoc]
      exact h b hb

theorem normal (datos : Datos) (hu : ¬3∣b) (hn : techoC b≤N) :
    N≤tarifa*b*#{y∈band N | b∈ruta y (Lector.largo y)} := by
  have hp : 0<b := Nat.pos_of_ne_zero (fun e => hu (e.symm ▸ dvd_zero 3))
  obtain ⟨V,hV,h⟩ := datos.aterriza le_rfl (by omega : b<2*b) hu hn
  rw [tarifa,Nat.mul_assoc _ 22]
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y hy
  obtain ⟨hl,hr,ho,i,hi,ht⟩ := hV _ hy
  have he := ampliar_lectura (z:=y) ⟨hi.start le_rfl,i,ht,hi.1⟩ hp
  obtain ⟨hb,j,hj,hf⟩ := he
  exact mem_filter.mpr ⟨mem_band.mpr ⟨hl,hr,ho⟩,
    esta.mpr ⟨j,hj.trans (reloj_largo hp hb),hf⟩⟩

theorem natural (datos : Datos) (hs : ∀ b∈S, ¬3∣b ∧ b≤D)
    (hn : techoC D≤N) : N*S.card≤tarifa*saldo S 1 0 N := by
  have hv := junta (N:=N) (K:=tarifa) S (band N) id
    (fun b hb => normal datos (hs _ hb).1 ((arranque (hs _ hb).2).trans hn))
  refine hv.trans (Nat.mul_le_mul_left _ ?_)
  simp only [saldo,one_mul,Nat.add_zero,id_eq]
  exact sum_le_sum_of_subset fun _ h => mem_range.mpr (mem_band.mp h).2.1

theorem movil (datos : Datos) (hs : ∀ b∈S, ¬3∣b ∧ b≤D)
    (hn : techoC D≤N) (hh : Hasta (freno D) (costeC D) N M a) :
    N*S.card≤2*tarifa*saldo S M a N := by
  apply junta _ _ (fun i => M*i+a)
  intro b hb
  obtain ⟨hu,hd⟩ := hs _ hb
  have hp : 0<b := Nat.pos_of_ne_zero (fun e => hu (e.symm ▸ dvd_zero 3))
  have h := primera_corta datos le_rfl (by omega : b<2*b) hu ((arranque hd).trans hn)
    (hh.mono (freno_mono hd) (costo hd))
  rw [Nat.mul_assoc 2,tarifa,Nat.mul_assoc _ 22]
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,lee hp hg⟩

#print axioms junta
#print axioms normal
#print axioms natural
#print axioms movil

end
end Encuentros
