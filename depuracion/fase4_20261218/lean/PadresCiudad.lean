import Ciudad
import QuinceMenos

/-!
  El núcleo contrasta las 1360 terminaciones de los 6800 padres.
  Los restos se toman directamente de la reducción de QuinceMenos.
-/
namespace SegundaVuelta
open Salidas Reinicios

def unicas : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, x::xs => if p=x then unicas x xs else x::unicas x xs

theorem pertenece {x p : ℕ} {l : List ℕ} (h : x∈l) : x=p ∨ x∈unicas p l := by
  induction l generalizing p with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    rw [unicas]
    rcases List.mem_cons.mp h with e|h'
    · by_cases hy : p=y
      · exact Or.inl (e.trans hy.symm)
      · exact Or.inr (by rw [ite_eq_right hy];exact List.mem_cons.mpr (Or.inl e))
    · rcases ih h' (p:=y) with he|h0
      · by_cases hy : p=y
        · exact Or.inl (he.trans hy.symm)
        · exact Or.inr (by rw [ite_eq_right hy];exact List.mem_cons.mpr (Or.inl he))
      · right
        split
        · exact h0
        · exact List.mem_cons.mpr (Or.inr h0)

def porBits : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _+1, [] => []
  | h+1, x::xs =>
    porBits h ((x::xs).filter (fun v => v.testBit h)) ++
    porBits h ((x::xs).filter (fun v => !(v.testBit h)))

theorem conserva {r : ℕ} {l : List ℕ} (h : r∈l) (i : ℕ) : r∈porBits i l := by
  induction i generalizing l with
  | zero => exact h
  | succ i ih =>
    cases l with
    | nil => exact False.elim (List.not_mem_nil h)
    | cons x xs =>
      rw [porBits,List.mem_append]
      cases e : r.testBit i with
      | false => exact Or.inr (ih (List.mem_filter.mpr ⟨h,by simp [e]⟩))
      | true => exact Or.inl (ih (List.mem_filter.mpr ⟨h,e⟩))

def bloque (j : ℕ) : List ℕ :=
  (QuinceMenos.pendientes.map (·%65536)).filter fun a => a/8192 == j

def bajas (j : ℕ) : List ℕ := unicas 65536 (porBits 13 (bloque j))

theorem bajaReal {r : ℕ} (hr : r∈QuinceMenos.pendientes) :
    r%65536∈bajas (r%65536/8192) := by
  have e : r%65536 ∈ QuinceMenos.pendientes.map (·%65536) :=
    List.mem_map.mpr ⟨r,hr,rfl⟩
  have m : r%65536 ∈ bloque (r%65536/8192) := List.mem_filter.mpr ⟨e,by simp⟩
  exact (pertenece (p:=65536) (conserva m 13)).resolve_left (by omega)

def mitadesExtra (r : ℕ) : ℕ :=
  match peso 16 r with
  | 11 => 0
  | 12 => 2
  | 13 => 3
  | 14 => 5
  | 15 => 6
  | _ => 8

def comprueba (r : ℕ) : Bool :=
  let d := mitadesExtra r
  (List.range 17).all (fun i => decide (r≤iterar i r ∧ 2^i≤3^peso i r)) &&
    decide (2^d*(2*r) ≤ iterar 16 r ∧ iterar 16 r + 2^d*5 < 2^d*(4*r) ∧
            2^d*(2*589824) ≤ avance r ∧ avance r < 2^d*(4*589824))

theorem deControl {r : ℕ} (h : comprueba r=true) : Cabecera r (mitadesExtra r) := by
  unfold comprueba at h
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp a i (List.mem_range.mpr (by omega))),
    of_decide_eq_true b⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem control0 : (bajas 0).length=167 ∧ (bajas 0).all comprueba=true := by decide +kernel
theorem control1 : (bajas 1).length=178 ∧ (bajas 1).all comprueba=true := by decide +kernel
theorem control2 : (bajas 2).length=165 ∧ (bajas 2).all comprueba=true := by decide +kernel
theorem control3 : (bajas 3).length=169 ∧ (bajas 3).all comprueba=true := by decide +kernel
theorem control4 : (bajas 4).length=169 ∧ (bajas 4).all comprueba=true := by decide +kernel
theorem control5 : (bajas 5).length=173 ∧ (bajas 5).all comprueba=true := by decide +kernel
theorem control6 : (bajas 6).length=173 ∧ (bajas 6).all comprueba=true := by decide +kernel
theorem control7 : (bajas 7).length=166 ∧ (bajas 7).all comprueba=true := by decide +kernel

theorem controlReal (i : ℕ) (hi : i<8) : (bajas i).all comprueba=true := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with
    e|e|e|e|e|e|e|e <;> subst i
  · exact control0.2
  · exact control1.2
  · exact control2.2
  · exact control3.2
  · exact control4.2
  · exact control5.2
  · exact control6.2
  · exact control7.2

theorem cabeceraReal {r : ℕ} (hr : r∈QuinceMenos.pendientes) :
    Cabecera r (mitadesExtra (r%65536)) := by
  have hc := deControl (List.all_eq_true.mp (controlReal (r%65536/8192) (by omega)) _ (bajaReal hr))
  have he := alzarCabecera hc (r/65536)
  rw [Nat.mod_add_div] at he
  exact he

theorem porPadre {r k s f : ℕ} (hr : r∈QuinceMenos.pendientes)
    (hk : 26≤k) (hf : f=1 ∨ f=3) :
    let d := mitadesExtra (r%65536)
    ∃ t₀, ∀ i : ℕ, Danza (r+589824*(t₀+periodo d k s*i)) d k s f :=
  ciudad (cabeceraReal hr) hk hf

#print axioms QuinceMenos.cuenta
#print axioms controlReal
#print axioms cabeceraReal
#print axioms porPadre
end SegundaVuelta
