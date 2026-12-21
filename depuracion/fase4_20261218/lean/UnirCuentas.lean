import RamasPar
import Devolver

/- Completaciones de los bits restantes. En el corte se permite cualquier
   petición de signo no resuelta. Una reunión ya comprobada es absorbente. -/
namespace EnlacePar
open Letras CifrasVuelta
variable {n i : ℕ} {u v : Letras.Vector}

def representa (n i : ℕ) (v : Letras.Vector) :=
  acotado n v ∧ ∀ f : Ficha, f.w+n ≤ 389 → toma v f = cuenta n i f

theorem utiliza {f : Ficha} {b : Bool}
    (h : representa n i v) (e : f.w+(n+1) ≤ 389) :
    valor (toma v) (Letras.paso (388-n) f b) =
    valor (cuenta n i) (Letras.paso (388-n) f b) := by
  unfold Letras.paso
  split
  · rfl
  · apply h.2
    change f.w + b.toNat + n ≤ 389
    cases b <;> simp <;> omega

theorem incorpora (hn : n < 373)
    (hu : representa n (destino (388-n) i false) u)
    (hv : representa n (destino (388-n) i true) v) :
    representa (n+1) i (volver (388-n) u v) := by
  refine ⟨mantiene hn hu.1 hv.1 _,?_⟩
  intro f e
  rw [recurre hn hu.1 hv.1,utiliza hu e,utiliza hv e,cuenta,aplica]

def nada : Letras.Vector := ⟨0,0,0,0⟩

theorem vacia (n : ℕ) : representa n 1 nada := by
  constructor
  · intro f
    simp [toma,tomaCon,nada]
  · intro f _
    rw [muerto]
    simp [toma,tomaCon,nada]

def final : Letras.Vector := ⟨CifrasVuelta.unos 390,CifrasVuelta.unos 390,CifrasVuelta.unos 390,CifrasVuelta.unos 390⟩
def fondo : ℕ → Letras.Vector
  | 0 => final
  | n+1 => volver (388-n) (fondo n) (fondo n)

theorem terminal (f : Ficha) :
    toma final f = if f.w < 390 then 1 else 0 := by
  simp [toma,tomaCon,final,CifrasVuelta.inicio]

theorem sin_vecino (hn : n ≤ 321) (h : i ≠ 1) : representa n i (fondo n) := by
  induction n generalizing i with
  | zero =>
    rw [fondo]
    constructor
    · intro f
      rw [terminal]
      split <;> omega
    · intro f e
      rw [terminal,ite_eq_left (by omega)]
      simp [cuenta,h]
  | succ n ih =>
    have d (b : Bool) : destino (388-n) i b=0 := by
      rw [destino,ite_eq_right (by omega)]
    rw [fondo]
    exact incorpora (by omega) (ih (by omega) (by rw [d];decide))
      (ih (by omega) (by rw [d];decide))

def recortar (v : Letras.Vector) : Letras.Vector :=
  ⟨bajos 69 v.a,bajos 69 v.p,bajos 69 v.b,bajos 69 v.q⟩

theorem corte (v : Letras.Vector) (f : Ficha) :
    toma (recortar v) f = if f.w < 69 then toma v f else 0 := by
  obtain ⟨w,r,s⟩ := f
  cases r <;> cases s <;> simp [toma,tomaCon,recortar,corta]

theorem hasta (h : representa 321 i v) :
    representa 321 i (recortar v) := by
  constructor
  · intro f
    rw [corte]
    split
    · exact h.1 f
    · exact Nat.zero_le _
  · intro f e
    rw [corte,ite_eq_left (by omega)]
    exact h.2 f e

#print axioms incorpora
#print axioms sin_vecino
#print axioms hasta
end EnlacePar
