import RamasInversas
import FilasPar

/- La exclusión por ganancia es un corte inferior de las cifras del
   vector. Empaquetamos los pesos del mismo modo que en F4-113. -/
namespace AlturaInversa
open Salidas Reinicios Letras EnlacePar CifrasVuelta
variable {n i j : ℕ} {c : Estado} {u v : Letras.Vector}

def codifica (n i : ℕ) (c : Estado) (v : Letras.Vector) :=
  acotado n v ∧ ∀ f : Ficha, f.w+n≤389 → toma v f=finales n i c f

def cortaPeso (j : ℕ) (v : Letras.Vector) : Letras.Vector :=
  if j=0 then v else ⟨altos j v.a,altos j v.p,altos j v.b,altos j v.q⟩

theorem peso_cortado (j : ℕ) (v : Letras.Vector) (f : Ficha) :
    toma (cortaPeso j v) f=if j≤f.w then toma v f else 0 := by
  by_cases a : j=0
  · simp [cortaPeso,a]
  obtain ⟨w,b,p⟩ := f
  cases b <;> cases p <;> simp [cortaPeso,a,toma,tomaCon,deja]

theorem paso_valor {f : Ficha} {b : Bool}
    (h : codifica n i c v) (e : f.w+(n+1) ≤ 389) :
    valor (toma v) (Letras.paso (388-n) f b) =
    valor (finales n i c) (Letras.paso (388-n) f b) := by
  unfold Letras.paso
  split
  · rfl
  · apply h.2
    change f.w + b.toNat + n ≤ 389
    cases b <;> simp <;> omega

def devuelve (j : ℕ) (c : Estado) (u v : Letras.Vector) :=
  cortaPeso (minimo j c) (volver j u v)

theorem rama (hn : n < 373)
    (hu : codifica n (destino (388-n) i false) (cambio (388-n) c false) u)
    (hv : codifica n (destino (388-n) i true) (cambio (388-n) c true) v) :
    codifica (n+1) i c (devuelve (388-n) c u v) := by
  constructor
  · intro f
    rw [devuelve,peso_cortado]
    split
    · exact mantiene hn hu.1 hv.1 _ _
    · exact Nat.zero_le _
  · intro f e
    rw [devuelve,peso_cortado,recurre hn hu.1 hv.1,paso_valor hu e,paso_valor hv e,
      finales,devolver,prueba,prueba]
    split <;> simp [*,valor]

theorem muerto_1 (n : ℕ) (c : Estado) : codifica n 1 c nada := by
  refine ⟨(vacia n).1,fun f _ => ?_⟩
  simp [vacio,nada,toma,tomaCon]

theorem fin_cuenta (h : i≠1) (c : Estado) :
    codifica 0 i c (cortaPeso (minimo 389 c) final) := by
  constructor
  · intro f
    rw [peso_cortado,terminal]
    split_ifs <;> omega
  · intro f a
    simp only [peso_cortado,terminal,finales,h,↓reduceIte]
    split_ifs <;> omega

theorem hasta_68 (h : codifica 321 i c v) : codifica 321 i c (recortar v) := by
  constructor
  · intro f
    rw [corte]
    split
    · exact h.1 _
    · exact Nat.zero_le _
  · intro f e
    rw [corte,ite_eq_left (by omega)]
    exact h.2 f e

#print axioms rama
#print axioms fin_cuenta
#print axioms hasta_68
end AlturaInversa
