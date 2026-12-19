import Raices

/-!
  Ratón y Leonas. Una fila por padre, con multiplicidades según el peso inicial.
  Se permite que el último periodo de t exceda el intervalo a cubrir.
-/
namespace Raices
open Finset IgualdadIdentitaria QuinceMenos Reinicios Prefijos

def inicial (r : ℕ) := peso 16 r

def hist : List ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [] => (0,0,0,0,0,0,0)
  | x::s =>
    let (a,b,c,d,e,f,g) := hist s
    match x with
    | 11 => (a+1,b,c,d,e,f,g)
    | 12 => (a,b+1,c,d,e,f,g)
    | 13 => (a,b,c+1,d,e,f,g)
    | 14 => (a,b,c,d+1,e,f,g)
    | 15 => (a,b,c,d,e+1,f,g)
    | 16 => (a,b,c,d,e,f+1,g)
    | _ => (a,b,c,d,e,f,g+1)

set_option maxRecDepth 30000 in
theorem perfil : hist (pendientes.map inicial) = (2625,2465,1250,385,70,5,0) := by
  decide +kernel

theorem suma_hist (F : ℕ → ℕ) (s : List ℕ) {a b c d e f : ℕ}
    (h : hist s = (a,b,c,d,e,f,0)) :
    (s.map F).sum = a*F 11 + b*F 12 + c*F 13 + d*F 14 + e*F 15 + f*F 16 := by
  induction s generalizing a b c d e f with
  | nil =>
    simp [hist] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    simp
  | cons x s ih =>
    obtain ⟨a',b',c',d',e',f',g',he⟩ :
        ∃ a' b' c' d' e' f' g', hist s = (a',b',c',d',e',f',g') := by
      cases h' : hist s with
      | mk u t =>
        obtain ⟨v,w,y,z,j,k⟩ := t
        exact ⟨_,_,_,_,_,_,_,rfl⟩
    rw [hist, he] at h
    simp only [List.map_cons,List.sum_cons]
    dsimp only at h
    split at h <;> simp only [Prod.mk.injEq] at h
    all_goals
      first
      | obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
        rw [ih he]
        ring
      | omega

private theorem con_repetidos (F : ℕ → ℕ) (s : List ℕ) :
    ∑ x ∈ s.toFinset, F x ≤ (s.map F).sum := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases e : x ∈ s.toFinset
    · rw [insert_eq_of_mem e]
      omega
    · rw [sum_insert e]
      exact Nat.add_le_add_left ih _

def numero (n k : ℕ) :=
  paquete corte (2^(n+2)) k n % (2^(n+2)-1)

def limiteLista (n : ℕ) :=
  1 + (2625*numero n 11 + 2465*numero n 12 + 1250*numero n 13 +
      385*numero n 14 + 70*numero n 15 + 5*numero n 16)

theorem suma_padres (n : ℕ) (hd : pendientes.Nodup) :
    1 + (∑ r ∈ padres, numero n (inicial r)) = limiteLista n := by
  have ht := suma_hist (numero n) _ perfil
  rw [List.map_map] at ht
  rw [padres,List.sum_toFinset _ hd,limiteLista]
  exact congrArg (1 + ·) ht

theorem por_padre (r n : ℕ) : #(ramas r n) = numero n (inicial r) := by
  have h : 2^n < 2^(n+2)-1 := by
    have : 0 < 2^n := by positivity
    rw [pow_add]
    omega
  have e := lectura (arbol r) corte h
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^(n+2))] at e
  exact e.symm

theorem tope (n : ℕ) : #(lista n) ≤ limiteLista n := by
  let F := fun r => numero n (inicial r)
  have hb : ∑ r ∈ padres, F r ≤ (pendientes.map F).sum := by
    rw [padres]
    exact con_repetidos F _
  have ht := suma_hist (numero n) _ perfil
  rw [List.map_map] at ht
  change (pendientes.map F).sum = _ at ht
  rw [ht] at hb
  rw [lista]
  refine (card_insert_le _ _).trans ?_
  rw [Nat.add_comm _ 1]
  refine Nat.add_le_add_left ((card_biUnion_le).trans ((sum_le_sum ?_).trans hb)) _
  intro r _
  exact card_image_le.trans_eq (por_padre r n)

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem limite565 : #(lista 546) < 2^526 :=
  (tope _).trans_lt (by decide +kernel)

theorem limite640 : #(lista 621) < 2^597 :=
  (tope _).trans_lt (by decide +kernel)

#print axioms perfil
#print axioms suma_padres
#print axioms por_padre
#print axioms tope
#print axioms limite565
#print axioms limite640
end Raices
