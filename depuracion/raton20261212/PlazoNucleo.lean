/- El plazo óptimo para el par original, con los dos relojes libres. -/
import SincroniaNucleo

namespace PodaM
open Salidas PruebaM Copa

def evita (z : Nat) : Nat → Nat → Bool
  | 0,x => x != z
  | n+1,x => (x != z) && evita z n (T x)

theorem evitar {n x z : Nat} (he : evita z n x=true) (i : Nat) (hi : i≤n) :
    iterar i x ≠ z := by
  induction n generalizing x i with
  | zero =>
    rw [show i=0 by omega,iterar]
    simpa only [evita,bne_iff_ne] using he
  | succ n ih =>
    rw [evita,Bool.and_eq_true,bne_iff_ne] at he
    cases i with
    | zero => exact he.1
    | succ i => exact ih he.2 i (by omega)

def chequeo (a : Nat) : Bool :=
  evita (iterar (a+33) (729*M a)) (a+33) (M a) &&
  evita (iterar (a+33) (M a)) (a+33) (729*M a)

set_option maxHeartbeats 3000000 in
theorem iniciales : ∀ n : Fin 45, chequeo (39+2*n.val)=true := by decide +kernel

theorem inicio {a i j : Nat} (ha : 39≤a) (ho : a%2=1) (hc : a<128)
    (hi : i≤a+33) (hj : j≤a+33) : iterar i (M a) ≠ iterar j (729*M a) := by
  have h0 : chequeo (39+2*((a-39)/2))=true := iniciales ⟨(a-39)/2,by omega⟩
  rw [show 39+2*((a-39)/2)=a by omega,chequeo,Bool.and_eq_true] at h0
  intro he
  by_cases hl : i≤j
  · have hh := congrArg (iterar (a+33-j)) he
    rw [← sumar,← sumar,Nat.add_sub_of_le hj] at hh
    exact evitar h0.1 _ (by omega) hh
  have hh := congrArg (iterar (a+33-i)) he
  rw [← sumar,← sumar,Nat.add_sub_of_le hi] at hh
  exact evitar h0.2 _ (by omega) hh.symm

theorem exacto {a i j : Nat} (ha : 39≤a) (ho : a%2=1)
    (hi : i≤a+33) (hj : j≤a+33) :
    iterar i (M a)=iterar j (729*M a) ↔ i=a+33 ∧ j=a+33 ∧ Debuta a := by
  obtain ⟨h32,h33⟩ := catorce ha ho
  constructor
  · intro he
    by_cases hc : a<128
    · exact False.elim (inicio ha ho hc hi hj he)
    have hs := sincronizar (by decide : 33≤33) (by omega) hi hj he
    subst j
    by_cases ht : i≤a+32
    · have hh := congrArg (iterar (a+32-i)) he
      rw [← sumar,← sumar,Nat.add_sub_of_le ht,sumar a 32,sumar a 32,cima,arriba _ (by omega)] at hh
      exact False.elim (h32 ⟨32,32,by decide,by decide,hh.symm⟩)
    have hh : i=a+33 := by omega
    rw [hh,sumar a 33,sumar a 33,cima,arriba _ (by omega)] at he
    exact ⟨hh,hh,h33.mp ⟨33,33,by decide,by decide,he.symm⟩⟩
  rintro ⟨rfl,rfl,h⟩
  have hc := h33.mpr h
  have hm : 128≤a := by
    by_cases hl : a<128
    · unfold Debuta at h
      rw [Nat.mod_eq_of_lt (by omega : a<2^31)] at h
      simp only [List.mem_cons,List.not_mem_nil] at h
      rcases h with h|h|h|h|h <;> first | contradiction | omega
    omega
  rw [sumar a 33,sumar a 33,cima,arriba _ (by omega)]
  exact ((reloj (by omega : 33≤a-14) (by omega : 33≤a)).mp hc).symm

#print axioms iniciales
#print axioms exacto
end PodaM
