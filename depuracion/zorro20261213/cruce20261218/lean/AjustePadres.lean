import RestoElegido
import LimitesComunes

/-!
  Al leer j bits del origen reducido, el módulo restante es 3^(a+peso j r).
  El parámetro i se deduce de un único receptor y conserva su fecha.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime Salidas Reinicios
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {K : ℕ}
set_option exponentiation.threshold 2048
open Longitud

def Ajuste (j a r P D R K : ℕ) :=
  0<R ∧ a+peso j r≤P ∧ 4*R+3*j≤D ∧ r<2^(D-2*R-j) ∧
    2^(D+1)≤2^K*3^(R+(a+peso j r))

def Cabe (M r d K : ℕ) : Prop :=
  ∀ x : ℕ, 0<x → ¬3 ∣ x → ∃ i, 2*i≤2^K*x ∧
    tmap^[d] (M*i+r)=x ∧ ∃ b, d≤2*b ∧ 2^b*x≤M*i+r

theorem hallar (hr : r<2^(D-2*R-j)) (hx : 0<x)
    (h : t ≡ iterar j r [MOD 3^P]) (hw : a+peso j r≤P)
    (ht : 2^(D-2*R)*x≤t) (hd : 4*R+3*j≤D) :
    ∃ i, t=iterar j r+3^(a+peso j r)*i := by
  have hc : iterar j r ≤ t := by
    refine (crece j r).trans ((Nat.mul_le_mul_left _ hr.le).trans ?_)
    rw [←pow_add, Nat.add_sub_of_le (by omega : j≤D-2*R)]
    exact (Nat.le_mul_of_pos_right _ hx).trans ht
  exact (Nat.modEq_iff_exists_eq_add hc).mp (h.symm.of_dvd (pow_dvd_pow 3 hw))

theorem acopla (h : Full D R (P+R)) (hb : Ajuste j a r P D R K) :
    Cabe (2^j*3^a) r (D+j) K := by
  obtain ⟨hr,hw,hd,hb,hk⟩ := hb
  intro x hx hu
  obtain ⟨t,hm,he,ht,hp⟩ := inversa h hr hx hu (iterar j r)
  have hc := ht.lower (by omega)
  obtain ⟨i,hi⟩ := hallar hb hx hm hw hc hd
  have hv : iterar j (2^j*3^a*i+r)=t := by
    rw [Nat.add_comm,Nat.mul_assoc,(alzar j r (3^a*i)).1,
      ←Nat.mul_assoc,←pow_add,Nat.add_comm (peso j r),←hi]
  refine ⟨i,?_,?_,D-2*R-j,by omega,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^(R+(a+peso j r)))
    calc
      _ = 2*(3^R*(3^(a+peso j r)*i)) := by rw [pow_add];ring
      _ ≤ 2*(3^R*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 2*(2^D*x) := Nat.mul_le_mul_left _ hp
      _ ≤ (2^K*3^(R+(a+peso j r)))*x := by
        rw [←Nat.mul_assoc,←pow_succ']
        exact Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  · rw [Function.iterate_add_apply]
    exact (congrArg (tmap^[D]) ((RelojesLibres.recorrido _ _).trans hv)).trans he
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : j≤D-2*R)]
    exact hc.trans (hv ▸ crece _ _)

#print axioms hallar
#print axioms acopla
end
end Destino
