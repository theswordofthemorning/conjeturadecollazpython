/- Una ventana suficiente de índices para los siete candidatos. -/
import BandaIntervalo

namespace Banda
open Salidas Copa TresUnos SaltoTrece BloquesTrece SieteRelojes

theorem periodo (w i k : Nat) :
    9^i*w % 2^(k+3) = 9^(i%2^k)*w % 2^(k+3) := by
  obtain ⟨a,ha⟩ := giro k
  have ht : (9^(2^k))^(i/2^k)%2^(k+3) = 1 := by
    have hm : 1<2^(k+3) := by
      rw [Nat.pow_add]
      have : 0<2^k := Nat.pow_pos (by decide)
      omega
    rw [Nat.pow_mod,ha,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm,
        Nat.one_pow,Nat.mod_eq_of_lt hm]
  conv => lhs; arg 1; arg 1; arg 2; rw [← Nat.mod_add_div i (2^k)]
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_right_comm,Nat.mul_mod,ht,Nat.mul_one, Nat.mod_mod]

theorem acotado {w r k : Nat} (hw : w%2=1) (hr : w%8=r%8) (hr' : r<2^(k+3)) :
    ∃ i t, i<2^k ∧ 9^i*w=r+2^(k+3)*t := by
  obtain ⟨i,t,ht⟩ := alcanza w r k hw hr
  have h1 := periodo w i k
  rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr'] at h1
  refine ⟨i%2^k,(9^(i%2^k)*w)/(2^(k+3)),Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  rw [h1]; exact (Nat.mod_add_div _ _).symm

theorem bloque_cercano (w : Nat) (hw : w%4=1) :
    ∃ i, i<2^74 ∧ Bloque (9^i*w) 7 := by
  rcases (show w%8=1 ∨ w%8=5 by omega) with h|h
  · obtain ⟨i,t,hi,ht⟩ := acotado (w:=w) (r:=1161934272546705) (k:=48)
      (by omega) (by omega) (by decide)
    exact ⟨i,by omega,ht.symm ▸ clase (by decide) par t⟩
  · obtain ⟨i,t,hi,ht⟩ := acotado (w:=w) (r:=10167968363022992782821) (k:=74)
      (by omega) (by omega) (by decide)
    exact ⟨i,hi,ht.symm ▸ clase (by decide) impar t⟩

def Acierto (x : Nat) : Prop := ∃ d, 1≤d ∧ d≤7 ∧ Junta x (destino x d)

theorem hasta_bloque {w i : Nat} (hw : w%12=9)
    (ha : ∀ k, k<i → Acierto ((9^k*w)/4))
    (hb : Bloque (9^i*w) 7) : Bloque w 7 := by
  induction i generalizing w with
  | zero => simpa using hb
  | succ i ih =>
    have hc : Bloque (9*w) 7 := by
      rw [Nat.pow_succ,Nat.mul_assoc] at hb
      apply ih (by omega) _ hb
      intro k hk
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
      exact ha _ (by omega)
    obtain ⟨d,hd,hd',he⟩ := ha 0 (by omega)
    simp only [Nat.pow_zero,Nat.one_mul] at he
    have hh := escala (w/4) d
    rw [show 4*(w/4)+1=w by omega] at hh
    have h2 : Junta (w-1) (9^d*w-1) := by
      rw [show w-1=4*(w/4) by omega,← hh,Nat.add_sub_cancel]
      exact trans (cuatro _) (trans he (vuelta (cuatro _)))
    have hj := hc (d-1) (by omega)
    rw [← Nat.mul_assoc,← Nat.pow_succ,show (d-1).succ=d by omega] at hj
    have uno := trans h2 (vuelta hj)
    intro j hj'
    cases j with
    | zero => exact ⟨0,0,by simp⟩
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact trans uno (hc j (by omega))

theorem enlace (m : Nat) (hm : 0<m) (hv : Vecinos m) : Une m (2*m) := by
  obtain ⟨i,j,he⟩ := hv
  refine ⟨i+1,j+2,?_⟩
  rw [iterar, paso (3*m-1) (by omega),iterar, paso (6*m-1) (by omega),iterar,
      paso (9*m-1) (by omega)]
  exact he

theorem comun (m : Nat) (hm : m%2=1)
    (ha : m%4=3 → ∀ i, i<2^74 → Acierto ((9^i*(3*m))/4)) : Une m (2*m) := by
  apply enlace m (by omega)
  rcases (show m%4=1 ∨ m%4=3 by omega) with h|h
  · have := pareja (3*m) (by omega)
    rwa [show 3*(3*m)=9*m by omega] at this
  obtain ⟨i,hi,hb⟩ := bloque_cercano (3*m) (by omega)
  have hc := hasta_bloque (by omega) (fun j hj => ha h j (by omega)) hb
  have hj := hc 1 (by decide)
  rw [show 9^1*(3*m)=3*(9*m) by omega] at hj
  exact trans hj (vuelta (pareja _ (by omega)))

theorem mover (k v : Nat) (hv : 0<v) : Une (2^k*v) (3^k*v) := by
  induction k generalizing v with
  | zero => simpa using identidad v
  | succ k ih =>
    have hp : 0 < 2^k*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv
    have hh := ih (3*v) (by omega)
    rw [Nat.mul_left_comm (2^k), Nat.mul_left_comm (3^k)] at hh
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    exact (doble_triple _ hp).encadena hh

def Ventana (Y : Nat) : Prop :=
  ∀ k v : Nat, v%2=1 → Y≤2^k*v → 2^k*v≤384*Y →
    (3^k*v)%4=3 → ∀ i, i<2^74 → Acierto ((9^i*(3*(3^k*v)))/4)

theorem banda {Y : Nat} (hY : 0<Y) (hs : Ventana Y) : Hipotesis Y := by
  intro n hl hu
  obtain ⟨k,v,he,hv⟩ := descomponer n (by omega)
  rw [he] at hl hu ⊢
  have hm : (3^k*v)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hv]; simp
  have h1 := comun _ hm (hs k v hv hl hu)
  have h2 := mover k (2*v) (by omega)
  rw [Nat.mul_left_comm (2^k), Nat.mul_left_comm (3^k)] at h2
  exact (mover k v (by omega)).encadena (h1.encadena h2.inv)

theorem suficiencia {Y : Nat} (hY : 0<Y) (hs : Ventana Y) :
    ∀ n, 0<n → n≤72*Y → Llega n := hasta hY (banda hY hs)

#print axioms suficiencia


end Banda
