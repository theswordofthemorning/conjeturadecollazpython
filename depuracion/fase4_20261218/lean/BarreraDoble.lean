import IngresosPar
import FueraUtil

/- El origen puro tiene fecha mínima 21, sin etiquetas externas.
   Para los demás orígenes el plazo 667 usa además el control
   finito de ventanas hasta 635 y el coste acumulado. -/
namespace DobleIngreso
open Salidas Reinicios RelojPar BordeUtil
variable {v x y D d n t L z j u R : ℕ} {f : ℕ → ℚ} {s : ℚ}
set_option exponentiation.threshold 1800

theorem termina (m : y<x) (hj : j≤16+n+1)
    (p : x+1=2^(16+n)*u) (g : u%2=1) (e : iterar D y=iterar j x) :
    ∃ d, iterar d y=iterar (16+n) x ∧ D+(16+n)=j+d := by
  obtain ⟨i,f⟩ := Nat.exists_eq_add_of_le hj
  have b : iterar (D+i) y=iterar (16+n+1) x := by rw [f,sumar,sumar,e]
  obtain ⟨k,h,w⟩ := anterior (by omega) p g m b
  exact ⟨k,w,by omega⟩

theorem cero (e : x=origen 524287 373 v)
    (r : 2^n ∣ iterar 16 x+1) (m : y<x) (q : iterar d y=iterar (16+n) x) :
    0 < v := by
  by_contra! h
  have f : x=origen 524287 (peso d y) 0 := by simp [e,origen,Nat.eq_zero_of_le_zero h]
  have w := sobrepasa (by decide) (by decide +kernel) caso_util f r m q
  omega

theorem veintiuno :
    (∃ z D, 0<z ∧ z<524287 ∧ iterar D z=iterar 21 524287) ∧
    (∀ z D j, z<524287 → j<21 → iterar D z≠iterar j 524287) := by
  have e : 524287=origen 524287 373 0 := by simp [origen]
  have p : 524287+1=2^(16+3)*1 := by decide
  constructor
  · obtain ⟨z,h,b,f⟩ := fecha e (by decide) p (by decide)
    rcases f with w|w <;> exact ⟨z,_,h,b,w⟩
  · intro z D j m l q
    obtain ⟨i,w,_⟩ := termina m (by omega) p (by decide) q
    exact (Nat.lt_irrefl 0) (cero e (by decide +kernel) m w)

def censado (R : ℕ) (s : ℚ) :=
  ∀ L, 2^16*3^373 ≤ 2^L → L ≤ 635 →
    ∀ z, 524287 ≤ z → abre R 524287 373 L s z →
      ∀ h, sitio 524287 373 L h z → util 524287 h (iterar L z) →
        L=635 ∧ ∃ b, z=base b

theorem extrae (hr : 0<R) (et : etiqueta R 524287 s f) (c : censado R s)
    (e : x=origen 524287 373 v) (r : 2^n ∣ iterar 16 x+1)
    (m : y<x) (q : iterar d y=iterar (16+n) x) :
    ∃ t L z, d=t+L+n ∧ 635≤L ∧ iterar t y=z+2^L*v ∧ (L=635 → ∃ b, z=base b) := by
  obtain ⟨t,i,k,a,_,p,w,g,u,b,h,l,_⟩ :=
    forzosa (by decide) (by decide +kernel) caso_util hr et e r m q
  have v' (d : i≤635) := c i b d a h l k w g
  exact ⟨t,i,a,p,by by_contra! z; exact z.ne (v' z.le).1,u,fun p => (v' p.le).2⟩

#print axioms termina
#print axioms veintiuno
#print axioms extrae
end DobleIngreso
