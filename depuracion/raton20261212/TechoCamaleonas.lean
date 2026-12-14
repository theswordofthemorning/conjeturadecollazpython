/- Cuatro potenciales enteros ponen techo al mínimo de tramos. -/
import IntervaloCamaleonas

namespace Camaleonas

def soloUnos (s : Estado) := s=2 ∨ s=6 ∨ s=12
instance (s : Estado) : Decidable (soloUnos s) := by unfold soloUnos; infer_instance

def unoB (b : Bool) : Int := if b then 1 else 0
def ceroB (b : Bool) : Int := if b then 0 else 1

def PasoValido (s : Estado) (bit : Bool) :=
  let t := avanza s bit
  let q := unoB bit
  let e := ceroB bit
  let r := (cobra s bit:Int)
  let d := (fila s).d+4*r-q-3*e
  (fila s).a+3*r-2*q-e ≤ (fila t).a ∧
  (fila s).b+8*r-q-7*e ≤ (fila t).b ∧
  (fila s).c+r-2*e ≤ (fila t).c ∧ d ≤ (fila t).d ∧
  (t=1 → 0<d → (s=0 ∨ s=4) ∧ bit=false) ∧
  (t=4 → 0≤d → s=1 ∧ bit=true) ∧
  (soloUnos t → 0<d → (s=0 ∨ soloUnos s) ∧ bit=true) ∧ t≠0

instance (s : Estado) (b : Bool) : Decidable (PasoValido s b) := by
  unfold PasoValido
  dsimp only
  infer_instance

theorem control : ∀ s : Estado, ∀ b : Bool, PasoValido s b := by decide +kernel

theorem extremos : ∀ s : Estado, (fila s).a ≤ 2 ∧ (fila s).b ≤ 7 ∧ (fila s).c ≤ 1 ∧
    (0<(fila s).d → s=1 ∨ soloUnos s) ∧ (s=1 → (fila s).d=1) ∧ (s=4 → (fila s).d=0) := by
  decide +kernel

def Seguro (s : Estado) (m q e : Int) :=
    3*m-2*q-e ≤ (fila s).a ∧ 8*m-q-7*e ≤ (fila s).b ∧ m-2*e ≤ (fila s).c ∧
    4*m-q-3*e ≤ (fila s).d ∧
    (s=0 → q=0 ∧ e=0) ∧
    (s=1 → 0<4*m-q-3*e → q+1=e) ∧
    (s=4 → 0≤4*m-q-3*e → q=e) ∧
    (soloUnos s → 0<4*m-q-3*e → e=0)

theorem avanzar_seguro {s : Estado} {m q e : Int} (h : Seguro s m q e) (b : Bool) :
    Seguro (avanza s b) (m+cobra s b) (q+unoB b) (e+ceroB b) := by
  have hc := control s b
  unfold PasoValido at hc
  dsimp only at hc
  obtain ⟨h₁,h₂,h₃,h₄,ha,hb,hd,hn⟩ := hc
  obtain ⟨p₁,p₂,p₃,p₄,pa,pb,pc,pd⟩ := h
  obtain ⟨_,_,_,_,hs,ht⟩ := extremos s
  refine ⟨by omega,by omega,by omega,by omega,fun h => (hn h).elim,?_,?_,?_⟩
  · intro h he
    obtain ⟨hh,rfl⟩ := ha h (by omega)
    change q+0+1=e+1
    rcases hh with hh|hh
    · obtain ⟨_,_⟩ := pa hh
      omega
    · subst s; have := pc rfl (by change 0 < 4*(m+1)-(q+0)-3*(e+1) at he; omega)
      omega
  · intro h he
    obtain ⟨hh,rfl⟩ := hb h (by omega)
    change q+1=e+0
    subst s; have := pb rfl (by change 0 ≤ 4*(m+0)-(q+1)-3*(e+0) at he; omega)
    omega
  · intro h he
    obtain ⟨hh,rfl⟩ := hd h (by omega)
    change e+0=0
    rcases hh with hh|hh
    · have := (pa hh).2
      omega
    · rw [Int.add_zero]; exact pd hh (by
        have : cobra s true=0 := by rcases hh with h|h|h <;> subst s <;> rfl
        change 0 < 4*(m+cobra s true)-(q+1)-3*(e+0) at he
        omega)

theorem seguro (w : Palabra) :
    Seguro (fin 0 w) (R w) (w.count true) (w.count false) := by
  suffices ∀ v : Palabra, Seguro (fin 0 v.reverse) (R v.reverse)
      (v.reverse.count true) (v.reverse.count false) by simpa using this w.reverse
  intro v
  induction v with
  | nil =>
    change Seguro 0 0 0 0
    unfold Seguro
    decide +kernel
  | cons b v ih =>
    have hi := avanzar_seguro ih b
    rw [List.reverse_cons,R,(anexar _ _ 0).1,(anexar _ _ 0).2,List.count_append,List.count_append]
    cases b <;> simpa [coste,fin,unoB,ceroB,R] using hi

def techo (q e : Nat) :=
  if e=0 then if q=0 then 0 else 1
  else if q≤e then (2*q+e+2)/3
  else if q≤e+3 then e
  else min (2*e+1) ((q+7*e+7)/8)

theorem cotas (w : Palabra) :
    3*R w≤2*w.count true+w.count false+2 ∧
    8*R w≤w.count true+7*w.count false+7 ∧ R w≤2*w.count false+1 ∧
    (0<w.count false → w.count false<w.count true → 4*R w≤w.count true+3*w.count false) := by
  obtain ⟨ha,hb,hc,hd,_,h₁,_,h₂⟩ := seguro w
  obtain ⟨a,b,c,h,_⟩ := extremos (fin 0 w)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro he hq
  apply Nat.le_of_not_gt
  intro hn
  rcases h (by omega) with hs|hs
  · have := h₁ hs (by omega)
    omega
  · have := h₂ hs (by omega)
    omega

theorem maximo (w : Palabra) : R w ≤ techo (w.count true) (w.count false) := by
  have h := cotas w
  unfold techo
  split
  · split
    · cases w with
      | nil => exact Nat.le_refl 0
      | cons b w => cases b <;> simp_all
    · omega
  split
  · omega
  have := h.2.2.2 (by omega) (by omega)
  split <;> omega

#print axioms control
#print axioms cotas
#print axioms maximo
end Camaleonas
