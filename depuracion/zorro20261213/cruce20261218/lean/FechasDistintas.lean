import PesoPagos

/-!
  Para una referencia impar se usan las fechas 1,...,k.
  El corte es el mayor valor observado durante esas fechas.
-/
namespace Encuentros
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
variable {a b c d e i j k m n x y z B D H K M N T : ℕ} {S U : Finset ℕ}

def marcas (x k : ℕ) : Finset ℕ := (range k).image (fun i => camino (i+1) x)
def alto (x k : ℕ) := (marcas x k).sup id
def distintas (x k : ℕ) := ∀ i j, 0 < i → i < j → j≤k → collatz^[i] x≠collatz^[j] x

theorem fechas : b∈marcas x k ↔ ∃ i≤k, 0 < i ∧ collatz^[i] x=b := by
  simp only [marcas,mem_image,mem_range,reloj]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i+1,hi,Nat.succ_pos _,he⟩
  rintro ⟨_|i,hi,hp,he⟩
  · omega
  exact ⟨i,hi,he⟩

theorem incluye (h : k≤K) : marcas x k⊆ruta x K := by
  intro b hb
  obtain ⟨i,hi,_,he⟩ := fechas.mp hb
  exact esta.mpr ⟨i,hi.trans h,he⟩

theorem vale (hx : Odd x) (hb : b∈marcas x k) : ¬3∣b ∧ b≤alto x k := by
  refine ⟨?_,le_sup (f:=id) hb⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  rw [reloj]
  exact odd_stays_unit hx i

theorem numero (h : distintas x k) : (marcas x k).card=k := by
  unfold marcas
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  simp only [reloj] at he
  rcases lt_trichotomy i j with e|e|e
  · exact (h _ _ (Nat.succ_pos _) (Nat.succ_lt_succ e) (mem_range.mp hj) he).elim
  · exact e
  exact (h _ _ (Nat.succ_pos _) (Nat.succ_lt_succ e) (mem_range.mp hi) he.symm).elim

theorem varias (h : ¬Futuro.repite x) (k : ℕ) : distintas x k :=
  fun i j _ hi _ he => h ⟨i,j,hi,he⟩

open Filter Topology CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage
open Ratón.Tronco Longitud Power
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1000000

theorem natural_distintas (datos : Datos) (hx : Odd x) (h : distintas x k)
    (hk : k≤K) (hn : techoC (alto x k)≤N) :
    N*k≤tarifa*cruce x K 1 0 N := by
  have ht := natural datos (fun _ hb => vale hx hb) hn
  rw [numero h] at ht
  exact ht.trans (Nat.mul_le_mul_left _ (extiende (incluye hk) _ _ _))

theorem movil_distintas (datos : Datos) (hx : Odd x) (h : distintas x k)
    (hk : k≤K) (hn : techoC (alto x k)≤N) (hh : Hasta (freno (alto x k)) (costeC (alto x k)) N M a) :
    N*k≤2*tarifa*cruce x K M a N := by
  have ht := movil datos (fun _ hb => vale hx hb) hn hh
  rw [numero h] at ht
  exact ht.trans (Nat.mul_le_mul_left _ (extiende (incluye hk) _ _ _))

theorem repetir (datos : Datos) (hx : Odd x)
    (hn : techoC (alto x k)≤N) (hh : Hasta (freno (alto x k)) (costeC (alto x k)) N M a)
    (hc : 2*tarifa*cruce x k M a N<N*k) :
    ∃ i j, 0 < i ∧ i < j ∧ j≤k ∧ collatz^[i] x=collatz^[j] x := by
  by_contra! h
  exact hc.not_ge (movil_distintas datos hx h le_rfl hn hh)

#print axioms fechas
#print axioms vale
#print axioms numero
#print axioms natural_distintas
#print axioms movil_distintas
#print axioms repetir

end
end Encuentros
