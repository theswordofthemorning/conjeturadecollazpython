import CodexBDiagonalUno

/- Codex B · Certificados legibles de progresiones completas.
   Se prueban una vez las reglas de los dos coeficientes enteros.
   Todos los controles posteriores se reducen en el núcleo. -/
namespace CodexBRectas
open Salidas CodexBFila CodexBCima CodexBPrimerExceso CodexBPotencialCaja
structure Recta where
  base : ℕ
  paso : ℕ
deriving DecidableEq

def valor (r : Recta) (t : ℕ) := r.base+r.paso*t
def escala (n : ℕ) (r : Recta) : Recta := ⟨n*r.base,n*r.paso⟩
def pred (r : Recta) : Recta := ⟨r.base-1,r.paso⟩
def sig (r : Recta) : Recta :=
  ⟨T r.base,if r.base%2=0 then r.paso/2 else 3*(r.paso/2)⟩
def mismo (x y : Recta) := decide (x.base=y.base ∧ x.paso=y.paso)
def le (x y : Recta) := decide (x.base≤y.base ∧ x.paso≤y.paso)
def lt (x y : Recta) := decide (x.base<y.base ∧ x.paso≤y.paso)
def adm (x : Recta) := decide (x.base%2=1 ∧ x.base%3≠2 ∧ x.paso%6=0)

variable {x y z b a : Recta} {n : ℕ}

theorem multiplicar (r : Recta) (n t : ℕ) : valor (escala n r) t=n*valor r t := by
  simp [valor,escala,mul_add,mul_assoc]

theorem anterior (g : 0<x.base) (t : ℕ) : valor x t=valor (pred x) t+1 := by
  simp only [valor,pred]
  omega

theorem igual (e : mismo x y=true) (t : ℕ) : valor x t=valor y t := by
  obtain ⟨s,k⟩ := of_decide_eq_true e
  unfold valor
  rw [s,k]

theorem menor (e : le x y=true) (t : ℕ) : valor x t≤valor y t := by
  obtain ⟨s,k⟩ := of_decide_eq_true e
  exact Nat.add_le_add s (Nat.mul_le_mul_right _ k)

theorem estricto (e : lt x y=true) (t : ℕ) : valor x t<valor y t := by
  obtain ⟨s,k⟩ := of_decide_eq_true e
  exact Nat.add_lt_add_of_lt_of_le s (Nat.mul_le_mul_right _ k)

theorem admite (e : adm x=true) (t : ℕ) : Admite (valor x t) := by
  obtain ⟨s,k,r⟩ := of_decide_eq_true e
  exact (CodexBEntornoZona.admite6 _ _ (dvd_mul_of_dvd_left
    (Nat.dvd_of_mod_eq_zero r) t)).mpr ⟨s,k⟩

theorem paridad (g : x.paso%2=0) (t : ℕ) : valor x t%2=x.base%2 := by
  have m := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero g) t
  unfold valor
  omega

theorem siguiente (g : x.paso%2=0) (t : ℕ) : T (valor x t)=valor (sig x) t := by
  obtain ⟨k,w⟩ := Nat.dvd_of_mod_eq_zero g
  simp only [valor,sig,T,w,Nat.mul_div_cancel_left _ (by decide : 0<2),mul_assoc]
  split_ifs <;> (try rw [mul_assoc 3 k]) <;> omega

def via (b y : Recta) : ℕ → Recta → Bool
  | 0,x => mismo x y
  | n+1,x => le x b && decide (x.paso%2=0) && via b y n (sig x)

theorem pasa (h : via b y n x=true) (t : ℕ) :
    iterar n (valor x t)=valor y t ∧ ∀ i<n, iterar i (valor x t)≤valor b t := by
  induction n generalizing x with
  | zero => exact ⟨igual h t,by simp⟩
  | succ n ih =>
    simp only [via,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨l,p⟩,r⟩ := h
    obtain ⟨u,w⟩ := ih r
    rw [←siguiente p] at u w
    refine ⟨u,?_⟩
    rintro (_|i) q
    · exact menor l t
    exact w i (by omega)

theorem sale (h : via b y n x=true) (g : lt b y=true) (t : ℕ) :
    Sale (valor b t) (valor x t) (valor y t) := by
  obtain ⟨e,q⟩ := pasa h t
  exact desde q (by rw [e];exact .fuera (estricto g t))

theorem dentro (h : via b y n x=true) (g : le y b=true) (t : ℕ) :
    Dentro (valor b t) n (valor x t) := by
  obtain ⟨e,q⟩ := pasa h t
  intro i p
  rcases p.eq_or_lt with r|r
  · rw [r,e];exact menor g t
  exact q i r

def racha (y : Recta) : ℕ → Recta → Bool
  | 0,x => mismo x y && decide (x.base%2=0 ∧ x.paso%2=0)
  | n+1,x => decide (x.base%2=1 ∧ x.paso%2=0) && racha y n (sig x)

theorem sube (h : racha y n x=true) (t : ℕ) :
    Sube (valor x t) (valor y t) ∧ valor y t%2=0 := by
  induction n generalizing x with
  | zero =>
    simp only [racha,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨m,l,g⟩ := h
    rw [←igual m t]
    exact ⟨.aqui _,(paridad g t).trans l⟩
  | succ n ih =>
    simp only [racha,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨m,l⟩,g⟩ := h
    exact ⟨.mas ((paridad l t).trans m) (by rw [siguiente l];exact (ih g).1),(ih g).2⟩

theorem pico (h : racha y n x=true) (t : ℕ) : cima (valor x t)=valor y t :=
  fin_unico (correcta _).1 (sube h t).1 (correcta _).2 (sube h t).2

end CodexBRectas

#print axioms CodexBRectas.siguiente
#print axioms CodexBRectas.pasa
#print axioms CodexBRectas.pico
