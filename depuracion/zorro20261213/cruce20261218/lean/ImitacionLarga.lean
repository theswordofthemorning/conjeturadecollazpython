import VentanasComunes
import Deslizantes

/-!
  Una excepción por la imitación más larga del recorrido, sin fijar su
  comienzo. El límite depende de la cantidad de datos binarios disponible.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

def largos (d k x : ℕ) :=
  ∃ i∈range (k-(d-1)), copia d (iterar i x)

theorem largas (hd : 6≤d) (k : ℕ) :
    Ley k (largos d k) (k*(15/2^d)) := by
  have ht : Ley d (copia d) (15/2^d) := ⟨repite d,(exacta hd).le⟩
  have hs := Baile.union (k:=k) (Q:=fun i x => copia d (iterar i x))
    (range (k-(d-1))) (fun i hi => ht.mueve (by have := mem_range.mp hi;omega))
  apply hs.sube
  rw [card_range]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)

def longitud (k : ℕ) := 3*(Nat.log 2 (k+1)+1)+3

theorem largas_log (k : ℕ) :
    Ley k (largos (longitud k) k) (2*(1/((k:ℝ)+1)^2)) := by
  apply (largas (d:=longitud k) (by unfold longitud;omega) k).sube
  have ht : ((k:ℝ)+1)^3*8 ≤ 2^longitud k := by
    have hh : (k:ℝ)+1 ≤ 2^(Nat.log 2 (k+1)+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (k+1)).le
    rw [longitud,pow_add,Nat.mul_comm 3, pow_mul,show (2:ℝ)^3 = 8 by norm_num]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 3) (by norm_num)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht,show 0≤((k:ℝ)+16)*((k:ℝ)+1)^2 by positivity]

theorem sin_largas (hw : Odd w) (c : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x =>
      largos (longitud (plazo m x)) (plazo m x) (c+w*x))) :=
  (rara_ley (H:=fun k => largos (longitud k) k) largas_log).serie hw c hm

theorem longitud_tramo (h : ¬largos (longitud k) k x)
    (hi : i+j≤k) (hc : copia j (iterar i x)) : j<longitud k := by
  by_contra! he
  have := show 0<longitud k by unfold longitud; omega
  refine h ⟨i,mem_range.mpr (by omega),?_⟩
  obtain ⟨g,hg,hu⟩ := hc
  exact ⟨g,hg,dvd_trans (Nat.pow_dvd_pow _ he) hu⟩

#print axioms largas
#print axioms largas_log
#print axioms sin_largas
#print axioms longitud_tramo
end
end Baile
