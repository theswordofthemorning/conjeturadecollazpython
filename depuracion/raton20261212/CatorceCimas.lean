/- Primer plazo al comparar cimas que difieren en catorce exponentes. -/
import ClasesCimas
import TablaCimas

namespace PodaM
open PruebaM Salidas

def Debuta (a : Nat) := a%2^31 ∈ [684105279,1328278079,736487199,1025462047]

theorem cortos : ∀ c ∈ [25,27,29,31], ∀ i j : Fin 34,
    iterar i.val (Z c) ≠ iterar j.val (Z (c+14)) := by decide +kernel

theorem clasificar {c : Nat} (hc : 25≤c) (ho : c%2=1) :
    ¬Corto c (c+14) 32 ∧ (Corto c (c+14) 33 ↔ Debuta (c+14)) := by
  by_cases hg : c<33
  · have hu : c ∈ [25,27,29,31] := by simp; omega
    have hh : ¬Corto c (c+14) 33 := by
      rintro ⟨i,j,hi,hj,he⟩
      exact cortos c hu ⟨i,by omega⟩ ⟨j,by omega⟩ he
    refine ⟨?_,?_⟩
    · rintro ⟨i,j,hi,hj,he⟩
      exact hh ⟨i,j,by omega,by omega,he⟩
    · refine ⟨fun h => False.elim (hh h), ?_⟩
      have hlt : c+14<2^31 := by omega
      unfold Debuta
      rw [Nat.mod_eq_of_lt hlt]
      simp only [List.mem_cons,List.not_mem_nil]
      intro h
      rcases h with h|h|h|h|h <;> first | contradiction | omega
  have h32 := corto_par (r:=29) (by omega : 29+3≤c) ho
  have h33 := corto_par (r:=30) (by omega : 30+3≤c) ho
  rw [vacia] at h32
  rw [cuatro] at h33
  refine ⟨fun h => List.not_mem_nil (h32.mp h),?_⟩
  change Corto c (c+14) (30+3) ↔ _
  rw [h33]
  simp only [Debuta,List.mem_cons,List.not_mem_nil]
  rw [clase (a:=342052632) ho (by decide) (by decide +kernel),
      clase (a:=664139032) ho (by decide) (by decide +kernel),
      clase (a:=368243592) ho (by decide) (by decide +kernel),
      clase (a:=512731016) ho (by decide) (by decide +kernel)]

theorem catorce {a : Nat} (ha : 39≤a) (ho : a%2=1) :
    ¬Corto (a-14) a 32 ∧ (Corto (a-14) a 33 ↔ Debuta a) := by
  have he := clasificar (by omega : 25≤a-14) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 14≤a)] at he

#print axioms catorce
end PodaM
