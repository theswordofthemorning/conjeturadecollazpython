/- Límite por peso para las quince fases, con cualquier número de tramos. -/
import PrecioFantasma
import PrefijoOnce

namespace Camaleonas
open Salidas TresUnos CambiosFantasma
open PuenteFases (referencia F)

def fases : List Nat := [1,5,7,10,17,25,37,55,82,41,61,91,136,68,34]

def Valida (cs : List Tramo) := ∀ c ∈ cs, 0<c.l ∧ c.g ∈ fases

def cuenta : List Tramo → Nat
  | [] => 0
  | c::cs => PuenteFases.peso c.l c.g + cuenta cs

def extra (q : Nat) := 4*(q/7) + q%7/3

theorem superaditiva (q r : Nat) : extra q + extra r ≤ extra (q+r) := by
  unfold extra
  omega

theorem vuelta (a b g : Nat) :
    PuenteFases.peso (a+b) g =
      PuenteFases.peso a g + PuenteFases.peso b (referencia a g) := by
  induction a generalizing g with
  | zero => simp [PuenteFases.peso,referencia]
  | succ a ih =>
    rw [Nat.succ_add, PuenteFases.peso, PuenteFases.peso, referencia, ih]
    omega

def periodo (g : Nat) := if g=1 then 7 else if g≤10 then 21 else 11

def Cota (l g : Nat) :=
  l ≤ PuenteFases.peso l g + 3 + extra (PuenteFases.peso l g)

instance (l g : Nat) : Decidable (Cota l g) := by unfold Cota; infer_instance

set_option maxHeartbeats 1000000 in
theorem tabla : ∀ g ∈ fases,
    0<periodo g ∧ referencia (periodo g) g=g ∧
    periodo g ≤ PuenteFases.peso (periodo g) g + extra (PuenteFases.peso (periodo g) g) ∧
    ∀ k : Fin (periodo g), Cota k.val g := by
  decide +kernel

theorem por_tramo (g : Nat) (hg : g ∈ fases) (l : Nat) : Cota l g := by
  obtain ⟨hp,hr,he,hb⟩ := tabla g hg
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l<periodo g
    · exact hb ⟨l,h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    subst l
    have hi := ih k (by omega)
    unfold Cota at hi ⊢
    rw [vuelta,hr]
    have := superaditiva (PuenteFases.peso (periodo g) g) (PuenteFases.peso k g)
    omega

theorem por_lista {cs : List Tramo} (hv : Valida cs) :
    pasos cs ≤ cuenta cs + 3*cs.length + extra (cuenta cs) := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    obtain ⟨_,hg⟩ := hv c (by simp)
    have h := por_tramo c.g hg c.l
    unfold Cota at h
    have hi := ih (fun a ha => hv a (by simp [ha]))
    rw [pasos,cuenta,List.length_cons]
    have := superaditiva (PuenteFases.peso c.l c.g) (cuenta cs)
    omega

theorem igual {l x g : Nat} (h : Sigue l x g) : peso l x = PuenteFases.peso l g := by
  induction l generalizing x g with
  | zero => rfl
  | succ l ih =>
    obtain ⟨hp,hs⟩ := h
    rw [peso,PuenteFases.peso,hp,ih hs]

theorem peso_total {cs : List Tramo} {x : Nat} (h : Imitacion x cs) :
    peso (pasos cs) x = cuenta cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hs,ht⟩ := h
    rw [pasos,InicioTernario.peso_suma,igual hs,ih ht,cuenta]

theorem frontera {cs : List Tramo} {x : Nat} (hv : Valida cs) (h : Imitacion x cs) :
    7*pasos cs ≤ 11*peso (pasos cs) x + 21*cs.length := by
  rw [peso_total h]
  have hp := por_lista hv
  unfold extra at hp
  omega

theorem primer_nivel {cs : List Tramo} {x k : Nat}
    (hv : Valida cs) (h : Imitacion x cs) (hl : pasos cs=654*k) (hq : peso (pasos cs) x=412*k) :
    46*k ≤ 21*cs.length := by
  have := frontera hv h
  omega

set_option exponentiation.threshold 4000 in
theorem retorno {cs : List Tramo} {x : Nat} (hx : 0<x) (hv : Valida cs) (h : Imitacion x cs)
    (hl : 0<pasos cs) (hr : iterar (pasos cs) x ≤ x) : pasos cs < 352*cs.length := by
  have hu := (Dirigir.producto (pasos cs) x).1
  have hb := Nat.le_of_mul_le_mul_right (Nat.le_trans hu (Nat.mul_le_mul_left _ hr)) hx
  have hc := Nat.pow_le_pow_left hb 3872
  rw [← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm (pasos cs),Nat.pow_mul 2] at hc
  have hd : 2^3872 < 3^2443 := by decide +kernel
  have he := Nat.lt_of_le_of_lt hc (Nat.pow_lt_pow_left hd (by omega))
  rw [← Nat.pow_mul] at he
  have hf := frontera hv h
  apply Nat.lt_of_not_ge
  intro hn
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<3) (show 2443*pasos cs ≤ peso (pasos cs) x * 3872 by omega))) he

#print axioms tabla
#print axioms por_lista
#print axioms frontera
#print axioms primer_nivel
#print axioms retorno
end Camaleonas
