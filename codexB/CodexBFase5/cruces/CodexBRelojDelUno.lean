import CodexBSaldoAtajo
import CodexBCancelarTotal

/- Codex B · Entre los viajeros que llegan al 1, d−2w se reparte
   por igual módulo todo entero positivo en cada progresión fija. -/
namespace CodexBRelojDelUno
open Hienas CodexBSaldoRelativo CodexBSaldoAtajo CodexBDensidadGao
open Salidas Reinicios CodexBClaseComun CodexBMediaComun CodexBClaseReloj
open Filter Topology
variable {m r k w x : ℕ}

def precio (m : ℕ) := 2*(m-1)
def resto (m r x : ℕ) := ∃ d, iterar d x=1 ∧ d≡r+2*peso d x [MOD m]
def quedan (x : ℕ) := if x=1 then 0 else if x=2 then 1 else 2

theorem coste (p : 0<m) : precio m+2 ≡ 0 [MOD m] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  exact ⟨2,by unfold precio;omega⟩

theorem ciclo (p : 0<m) (k : ℕ) :
    (C^[k] 1=1 ∨ C^[k] 1=2 ∨ C^[k] 1=4) ∧
    saldo (precio m) k 1+quedan (C^[k] 1)≡0 [MOD m] := by
  induction k with
  | zero => exact ⟨Or.inl rfl,by simp [cero,quedan,Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨t,h⟩ := ih
    rw [Function.iterate_succ_apply',CodexBDensidadGao.suma,add_assoc]
    rcases t with e|e|e <;> rw [e] at h ⊢
    · refine ⟨by decide,?_⟩
      rw [show saldo (precio m) 1 1=precio m by rw [CodexBDensidadGao.uno,cero,add_zero];rfl]
      change saldo (precio m) k 1+(precio m+2)≡0 [MOD m]
      exact ((coste p).add_left _).trans h
    · exact ⟨by decide,h⟩
    · exact ⟨by decide,h⟩

theorem compatible (p : 0<m) : Coherente 1 (precio m) m := by
  intro k l e
  have h := (ciclo p k).2
  rw [e] at h
  exact Nat.ModEq.add_right_cancel' _ (h.trans (ciclo p l).2.symm)

theorem transforma (p : 0<m) (k r w : ℕ) :
    k+precio m*w≡r [MOD m] ↔ k≡r+2*w [MOD m] := by
  have a : k+precio m*w+2*w≡k [MOD m] := by
    rw [add_assoc,←add_mul]
    simpa using ((coste p).mul_right w).add_left k
  exact ⟨fun h=>a.symm.trans (h.add_right _),fun h=>Nat.ModEq.add_right_cancel' _ (a.trans h)⟩

theorem llegada (p : 0<m) (t : iterar k x=1) (r : ℕ) :
    Casilla 1 (precio m) m r 0 x ↔ k≡r+2*peso k x [MOD m] := by
  have a := atajo (i:=0) (r:=r) (compatible p) (show iterar k x=iterar 0 1 from t)
  simpa only [zero_add,peso,mul_zero,add_zero,transforma p] using a

theorem identifica (p : 0<m) (r : ℕ) :
    Casilla 1 (precio m) m r 0=resto m r := by
  funext n
  apply propext
  constructor
  · intro t
    obtain ⟨d,u⟩ := CodexBEntrada.llega CodexBCancelarTotal.uno (dentro t)
    exact ⟨d,u,(llegada p u r).mp t⟩
  rintro ⟨d,u,e⟩
  exact (llegada p u r).mpr e

theorem reparte : ∃ μ, Comun (Clase 1) μ ∧ 0<μ ∧
    ∀ m, 0<m → ∀ r, Comun (resto m r) (μ/m) ∧ ∀ a b, 0<b →
      Tendsto (proporcion (resto m r) (Clase 1) a b) atTop (𝓝 (1/(m:ℝ))) := by
  obtain ⟨μ,q,v,h⟩ := todas (by decide : 0<1)
  refine ⟨μ,q,v,fun m p r=>?_⟩
  rw [←identifica p]
  exact h _ _ p (compatible p) r 0

end CodexBRelojDelUno
#print axioms CodexBRelojDelUno.compatible
#print axioms CodexBRelojDelUno.llegada
#print axioms CodexBRelojDelUno.identifica
#print axioms CodexBRelojDelUno.reparte
