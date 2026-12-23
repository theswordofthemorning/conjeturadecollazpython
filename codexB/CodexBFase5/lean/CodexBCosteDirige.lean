import CodexBEscalasPrecio

/- Codex B · El control de cola de fase 4 vale para cada líder
   finito de precio con una constante común. No se supone fuga. -/
namespace CodexBCosteDirige
open Salidas Reinicios Cota CodexBRecordPrecio CodexBCabezaRecord
open CodexBPrefijosPrecio CodexBRecordFinito CodexBCribaPrecio
variable {x j a i n q N : ℕ}

def piso (q : ℕ) := 32^(9280*q)

theorem tramo (x j : ℕ) (q : ℕ) :
    ∃ a≤j, iterar a x≤max x (2*piso q) ∧ ∀ k, a≤k → k<j → piso q≤ iterar k x := by
  classical
  by_cases u : ∀ k<j, piso q≤ iterar k x
  · exact ⟨0,Nat.zero_le _,le_max_left _ _,fun k _ g=>u k g⟩
  push Not at u
  obtain ⟨k,l,v⟩ := u
  let S := (Finset.range j).filter (fun i=>iterar i x<piso q)
  have w : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,v⟩⟩
  obtain ⟨z,r,f⟩ := Finset.exists_max_image S id w
  obtain ⟨s,p⟩ := Finset.mem_filter.mp r
  refine ⟨z+1,Finset.mem_range.mp s,le_trans ?_ (le_max_right _ _),?_⟩
  · rw [CodexBVisita.paso]
    unfold T
    split <;> omega
  intro d b g
  by_contra! t
  have m : d≤z := f d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr g,t⟩)
  omega

theorem llega_primera (h : Dirige x j) (e : j=a+i) :
    PrimeraAfin.Inicial i (iterar a x) := by
  intro d t g
  have p := (datos h).1
  have v := (datos h).2
  rw [←sumar,←sumar,←e] at g
  exact (supera p (by omega : a+d≤j) (v.2 _ (by omega))).ne g

theorem controla (h : Dirige x j) (l : 0<q) :
    (q-1)*2^j*iterar j x≤q*3^peso j x*max x (2*piso q) := by
  obtain ⟨a,t,e,g⟩ := tramo x j q
  have z : 2^a≤3^peso a x := by
    rcases Nat.eq_zero_or_pos a with rfl|v
    · simp [peso]
    exact (CodexBPrefijosPrecio.antes h v t).le
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le t
  have y := PrecioCamino.alta (llega_primera h rfl) (BasesPadres.positivo _ _ (datos h).1) q
    (fun d c=>by rw [←sumar];exact g _ (by omega) (by omega))
  have w : (q-1)*2^i*iterar i (iterar a x) ≤ q*3^peso i (iterar a x)*iterar a x := by
    rw [PrecioCamino.bruto] at y
    nth_rw 1 [show q=q-1+1 by omega] at y
    linarith only [y]
  rw [sumar,sumaPeso,pow_add,pow_add]
  calc
    _ = 2^a*((q-1)*2^i*iterar i (iterar a x)) := by ring
    _ ≤ 3^peso a x*(q*3^peso i (iterar a x)*iterar a x) := Nat.mul_le_mul z w
    _ = q*(3^peso a x*3^peso i (iterar a x))*iterar a x := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ e

theorem alto (h : Dirige x j) (l : piso q≤x) (p : 0<q) :
    (q-1)*2^j*iterar j x≤q*3^peso j x*x := by
  have u : PrimeraAfin.Inicial j x := llega_primera (a:=0) (i:=j) h (by simp)
  have y := PrecioCamino.alta u (datos h).1 q
    (fun d c=>l.trans (CodexBPrefijosPrecio.sube h c.le))
  rw [PrecioCamino.bruto] at y
  rw [show q=q-1+1 by omega] at y
  calc
    _ ≤ (q-1+1)*3^peso j x*x := by linarith only [y]
    _ = _ := by rw [Nat.sub_add_cancel p]

end CodexBCosteDirige

#print axioms CodexBCosteDirige.controla
#print axioms CodexBCosteDirige.alto

