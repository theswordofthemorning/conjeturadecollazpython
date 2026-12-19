import PrecioMixto
import IgualdadReceptora
import InyeccionDirecta
import Cota

/-!
  Un mismo prefijo sirve para todas las dianas positivas primas con 3
  y para cada resto, incluidos cero y los no invertibles módulo M.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}
open Salidas Reinicios Longitud Raices Five

theorem mixto (h : Completa m (j+a) D R) (hu : Nat.Coprime 3 m)
    (hm : 0<m) (hr : 0<R) (hd : 4*R+3*j≤D) (hb : r<2^(D-2*R-j)) :
    Cabe (2^j*3^a*m) r (D+j) D := by
  intro x hx hx'
  obtain ⟨t,ht,he,hp,hf⟩ := emitir h hu hm hr hx hx' (iterar j r)
  have hc := hp.lower (by omega)
  have ha : iterar j r ≤ t := by
    refine (Longitud.crece j r).trans ((Nat.mul_le_mul_left _ hb.le).trans ?_)
    rw [←pow_add,Nat.add_sub_of_le (by omega : j≤D-2*R)]
    exact (Nat.le_mul_of_pos_right _ hx).trans hc
  have hw : a+peso j r≤j+a := by have := Cota.tope j r;omega
  have ht' := ht.symm.of_dvd (Nat.mul_dvd_mul_left m (pow_dvd_pow 3 hw))
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add ha).mp ht'
  have hz : iterar j (2^j*3^a*m*i+r)=t := by
    rw [Nat.add_comm,Nat.mul_assoc,Nat.mul_assoc,(alzar j r _).1,hi,pow_add];ring
  refine ⟨i,?_,?_,D-2*R-j,by omega,?_⟩
  · have hl : i≤t := (Nat.le_mul_of_pos_left _ (by positivity : 0<m*3^(a+peso j r))).trans
      (by omega)
    exact (Nat.mul_le_mul (show 2≤3^R from by
      exact le_trans (by decide : 2≤3^1) (Nat.pow_le_pow_right (by decide) hr)) hl).trans hf
  · rw [Function.iterate_add_apply]
    exact (congrArg (tmap^[D]) ((RelojesLibres.recorrido _ _).trans hz)).trans he
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : j≤D-2*R)]
  exact hc.trans (hz ▸ Longitud.crece _ _)

theorem factorizar (hM : 0<M) :
    ∃ j a m, 0<m ∧ Nat.Coprime 2 m ∧ Nat.Coprime 3 m ∧
      M=2^j*3^a*m ∧ 2^(j+a)*m≤M ∧ j<M := by
  obtain ⟨j,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' 2 (by decide)
  have hp : 0<b := by by_contra! h;rw [show b=0 by omega,mul_zero] at he;omega
  obtain ⟨a,m,h3,ha⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp.ne' 3 (by decide)
  have hm : 0<m := by by_contra! h;rw [show m=0 by omega,mul_zero] at ha;omega
  have h2 : ¬2 ∣ m := fun hh => hb (ha.symm ▸ dvd_mul_of_dvd_right hh _)
  refine ⟨j,a,m,hm,Nat.prime_two.coprime_iff_not_dvd.mpr h2,
    Nat.prime_three.coprime_iff_not_dvd.mpr h3,by rw [he,ha,mul_assoc],?_,?_⟩
  · rw [pow_add,he,ha,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  rw [he]
  exact Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hp)

#print axioms mixto
#print axioms factorizar
end
end Destino
