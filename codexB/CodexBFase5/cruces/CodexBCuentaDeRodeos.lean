import CodexBTableroProtegido
import CodexBListasDeCincoNiveles

/- Codex B · Los pares directos y los que requieren rodeo se
   cuentan con los 25 tipos, incluida la diagonal. -/
namespace CodexBCuentaDeRodeos
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBCuentaDeSalidas (W)
open CodexBTableroProtegido (parte tabla cuenta positivas)
open CodexBListasDeCincoNiveles (directa enlace)
open CodexBCincoNiveles (admite bloqueo entrada limitada limite)
open CodexBPadresAltos (sin_repeticiones)
open Finset
open scoped Classical
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {i j r s : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 1200
set_option Elab.async false

theorem pertenece : r∈W ↔ Padre r := List.mem_toFinset
theorem cuantos : #W=6800 :=
  (List.toFinset_card_of_nodup sin_repeticiones).trans CodexBTachaPadres.padres.1

theorem grupo (a : i≤4) (b : j≤4) :
    #(W.filter fun r=>bloqueo r = i ∧ entrada r=j)=tabla i j := by
  have e : W.filter (fun r=>bloqueo r = i ∧ entrada r=j)=(parte i j).toFinset := by
    ext r
    simp [W,parte]
  have n : (parte i j).Nodup := sin_repeticiones.filter _
  rw [e,List.toFinset_card_of_nodup n,cuenta a b]

attribute [local irreducible] W

theorem ejemplo (a : i≤4) (b : j≤4) :
    ∃ r, Padre r ∧ bloqueo r = i ∧ entrada r=j := by
  have f := positivas a b
  rw [←grupo a b,card_pos] at f
  obtain ⟨r,h⟩ := f
  exact ⟨r,pertenece.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem suma (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ W, f (bloqueo r) (entrada r)) =
    ∑ i ∈ range 5, ∑ j ∈ range 5, tabla i j*f i j := by
  have a (r : ℕ) (_ : r∈W) : bloqueo r∈range 5 := mem_range.mpr (Nat.lt_succ_of_le (limitada _))
  rw [←sum_fiberwise_of_maps_to a]
  apply sum_congr rfl
  intro i l
  have b (r : ℕ) (_ : r∈W.filter fun x=>bloqueo x = i) : entrada r∈range 5 :=
    mem_range.mpr (Nat.lt_succ_of_le (limite _))
  rw [←sum_fiberwise_of_maps_to b]
  apply sum_congr rfl
  intro j u
  rw [filter_filter,←grupo (Nat.le_of_lt_succ (mem_range.mp l)) (Nat.le_of_lt_succ (mem_range.mp u))]
  apply sum_const_nat
  intro r v
  obtain ⟨_,d,e⟩ := mem_filter.mp v
  rw [d,e]

def valor (i : ℕ) :=
    ∑ m ∈ range 5, ∑ n ∈ range 5, tabla m n*(if i≤n then 1 else 0)
theorem cinco (f : ℕ → ℕ) : (∑ i ∈ range 5, f i)=f 0+f 1+f 2+f 3+f 4 := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
theorem altos (i : ℕ) (g : i≤4) : valor i=([6800,6536,6272,6010,5804] : List ℕ)[i]! := by
  unfold valor; simp only [cinco]
  interval_cases i <;> decide +kernel
theorem calculo : (∑ i ∈ range 5, ∑ j ∈ range 5, tabla i j*valor i)=44759070 := by
  simp only [cinco,altos 0 (by decide),altos 1 (by decide),altos 2 (by decide),
    altos 3 (by decide),altos 4 (by decide)]
  decide +kernel

noncomputable def directos := (W ×ˢ W).filter fun p=>directa p.1 p.2
noncomputable def rodeos := (W ×ˢ W).filter fun p=>¬directa p.1 p.2

theorem directa_fila (p : Padre r) :
    (∑ s ∈ W, if directa r s then 1 else 0)=valor (bloqueo r) := by
  have b := suma (fun _ j=>if bloqueo r≤j then 1 else 0)
  unfold valor
  rw [←b]
  apply sum_congr rfl
  intro s m
  simp only [enlace p (pertenece.mp m),admite]

theorem hay : #directos=44759070 := by
  rw [directos,card_filter,sum_product,←calculo]
  have a := suma (fun i _=>valor i)
  rw [←a]
  exact sum_congr rfl (fun _ h=>directa_fila (pertenece.mp h))

theorem resta (Z : Finset ℕ) (u : #Z=6800)
    (l : #((Z ×ˢ Z).filter (fun p=>directa p.1 p.2))=44759070) :
    #((Z ×ˢ Z).filter (fun p=>¬directa p.1 p.2))=1480930 := by
  have h := card_filter_add_card_filter_not (s:=Z ×ˢ Z)
    (fun p : ℕ × ℕ=>directa p.1 p.2)
  rw [l,card_product,u] at h
  omega

theorem faltan : #rodeos=1480930 := resta W cuantos hay

def universal (r : ℕ) := ∀ s, Padre s → directa r s ∧ directa s r
theorem centro (p : Padre r) : universal r ↔ bloqueo r=0 ∧ entrada r=4 := by
  constructor
  · intro h
    obtain ⟨s,b,t,e⟩ := ejemplo (i:=4) (j:=0) le_rfl (by decide)
    have a := (enlace p b).mp (h s b).1
    have u := (enlace b p).mp (h s b).2
    have := limite r
    unfold admite at a u
    omega
  rintro ⟨e,t⟩ s b
  rw [enlace p b,enlace b p,admite,admite,e,t]
  exact ⟨Nat.zero_le _,limitada s⟩

theorem centros : #(W.filter universal)=4098 := by
  have t : W.filter universal = W.filter (fun r=>bloqueo r=0 ∧ entrada r=4) := by
    ext r
    simp only [mem_filter]
    exact and_congr_right fun h=>centro (pertenece.mp h)
  rw [t,grupo (by decide) le_rfl]
  rfl

end CodexBCuentaDeRodeos
#print axioms CodexBCuentaDeRodeos.grupo
#print axioms CodexBCuentaDeRodeos.hay
#print axioms CodexBCuentaDeRodeos.faltan
#print axioms CodexBCuentaDeRodeos.centros
