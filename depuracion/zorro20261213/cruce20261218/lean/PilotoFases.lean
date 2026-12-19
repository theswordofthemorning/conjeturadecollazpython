import DesnivelPadres
import ComparaPadres

/-!
  El socio n−1 es menor que el miembro n del padre. Pedir que esté
  muy lejos a la hora de corte admite muchos falsos positivos en los
  6800 padres, aun exigiendo poca imitación en ambos.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

open Raices IgualdadIdentitaria

def Doble (d : ℕ) (ε : ℝ) (x : ℕ) :=
  let k := Nat.log 2 x
  equilibrada (copia d) d ε k x ∧ equilibrada (copia d) d ε k (x+1) ∧
    Rapido x ∧ Rapido (x+1)

theorem dos (hd : 0<d) (he : 0<ε) (he' : ε≤2) :
    Summable (costeQ (fun x => ¬Doble d ε x)) := by
  have ht (c : ℕ) : Summable (costeQ (fun x =>
      ¬equilibrada (copia d) d ε (Nat.log 2 x) (x+c))) := by
    simpa [plazo,Nat.add_comm c] using desequilibrio (repite d) hd he he'
      (by decide : Odd 1) c (by decide : 0<1)
  have hh : Summable (costeQ (fun x => lento (x+1))) := by
    simpa [Nat.add_comm] using afina serie (by decide : 0<1) 1
  simpa [Doble,lento,imp_iff_not_or] using serie_union (ht 0)
    (serie_union (ht 1) (serie_union serie hh))

def Vecinas (d : ℕ) (ε : ℝ) (r B t : ℕ) :=
  let x := sitio (r-1) t
  (B < Parejas.diferencia (Nat.log 2 x) x ∧ Parejas.distancia B (Nat.log 2 x) x) ∧
    Doble d ε x

theorem vecinos (hr : r ∈ padres) (hd : 0<d) (he : 0<ε) (he' : ε≤2) (B : ℕ) :
    ¬ Summable (costeQ (Vecinas d ε r B)) := by
  obtain ⟨ha,hb⟩ := en_rango hr
  change r<589824 at hb
  have ht := distinto hr
  have hh := vecino (r:=r-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)]) B
  intro hs
  exact hh ((conserva_iff (Q:=fun t => Doble d ε (sitio (r-1) t))
    (afina (dos hd he he') (by decide : 0<589824) (r-1)) _).mpr hs)

theorem piloto (B : ℕ) :
    ¬Summable (costeQ (Vecinas 6 (1/64) 212383 B)) := by
  apply vecinos _ (by decide) (by norm_num) (by norm_num)
  rw [padres,List.mem_toFinset]
  set_option maxRecDepth 80000 in
  set_option maxHeartbeats 0 in
    decide +kernel

theorem contraria (t : ℕ) :
    iterar 7 (sitio 212383 t) = iterar 7 (Franja.Centro 0 (sitio 212383 t)) := by
  have h : iterar 7 212383 = iterar 7 637151 ∧
      Reinicios.peso 7 212383=Reinicios.peso 7 637151+1 := by decide +kernel
  rw [show Franja.Centro 0 (sitio 212383 t)=637151+2^7*(3*(4608*t)) by
        unfold sitio Franja.Centro;ring,
      show sitio 212383 t=212383+2^7*(4608*t) by unfold sitio;ring,
      (Reinicios.alzar ..).1,(Reinicios.alzar ..).1,h.1,h.2,pow_succ,mul_assoc]

#print axioms dos
#print axioms vecinos
#print axioms piloto
#print axioms contraria
end
end Baile
