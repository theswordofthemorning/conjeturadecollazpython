/- Toda concatenación es realizable en una progresión de paso 2^j. -/
import ArmarCamaleonas

namespace Camaleonas
open CambiosFantasma Salidas TresUnos
open PuenteFases (F)

def Progresion (j : Nat) (P : Nat → Prop) := ∃ n, 0<n ∧ ∀ u, P (n+2^j*u)

theorem ajustar (j n : Nat) : ∃ t, (n+2^j*t)%3=2 := by
  have hh : 2^j%3≠0 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ]
      omega
  by_cases ha : n%3=2
  · exact ⟨0,by simpa⟩
  by_cases hb : (n+2^j)%3=2
  · exact ⟨1,by simpa⟩
  refine ⟨2,?_⟩
  rcases (show n%3=0 ∨ n%3=1 by omega) with hn|hn <;>
    rcases (show 2^j%3=1 ∨ 2^j%3=2 by omega) with ht|ht <;>
    simp [Nat.add_mod,Nat.mul_mod,hn,ht] at hb ⊢

theorem retroceso {j : Nat} {P : Nat → Prop} (h : Progresion j P) (g : Nat) :
    Progresion (j+1) (fun x => x%2=g%2 ∧ P (T x)) := by
  obtain ⟨n,hn,hu⟩ := h
  by_cases hp : g%2=0
  · refine ⟨2*n,by omega,?_⟩
    intro u
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact ⟨by omega,by rw [paso (n+2^j*u) (by omega)]; exact hu u⟩
  obtain ⟨t,ht⟩ := ajustar j n
  let a := (2*(n+2^j*t)-1)/3
  have hs : 3*a+1=2*(n+2^j*t) ∧ a%2=1 := by unfold a; omega
  refine ⟨a,by omega,?_⟩
  intro u
  rw [Nat.pow_succ',Nat.mul_assoc]
  refine ⟨by omega,?_⟩
  have hx := hu (t+3*u)
  rw [Nat.mul_add, Nat.mul_left_comm (2^j) 3] at hx
  rw [paso (n+(2^j*t+3*(2^j*u))) (by omega)]
  exact hx

theorem anteponer {j : Nat} {P : Nat → Prop} (h : Progresion j P) (l g : Nat) :
    Progresion (l+j) (fun x => Sigue l x g ∧ P (iterar l x)) := by
  induction l generalizing g with
  | zero =>
    obtain ⟨n,hn,hu⟩ := h
    rw [Nat.zero_add]
    exact ⟨n,hn,fun u => ⟨trivial,hu u⟩⟩
  | succ l ih =>
    obtain ⟨n,hn,hu⟩ := retroceso (ih (F g)) g
    rw [Nat.succ_add]
    refine ⟨n,hn,fun u => ?_⟩
    obtain ⟨he,hs,ht⟩ := hu u
    exact ⟨⟨he,hs⟩,ht⟩

theorem realizar (cs : List Tramo) : Progresion (pasos cs) (fun x => Imitacion x cs) := by
  induction cs with
  | nil => exact ⟨1,by decide,fun _ => trivial⟩
  | cons c cs ih => exact anteponer ih c.l c.g

theorem exacta {m q e : Nat} (hm : 2≤m) :
    (∃ x cs, 0<x ∧ x%3≠0 ∧ Valida cs ∧ cs.length≤m ∧ pasos cs=q+e ∧
        peso (q+e) x=q ∧ Imitacion x cs) ↔ e≤3*m+extra q := by
  constructor
  · rintro ⟨x,cs,_,_,hv,hl,hj,hq,hi⟩
    have hp := por_lista hv
    have hc := peso_total hi
    rw [hj,hq] at hc
    rw [←hc] at hp
    omega
  · intro h
    obtain ⟨cs,hv,hl,hq,hj⟩ := construir hm h
    obtain ⟨n,hn,hu⟩ := realizar cs
    obtain ⟨u,hx⟩ := ajustar (pasos cs) n
    exact ⟨_,cs,by omega,by omega,hv,hl,hj,by rw [←hj,peso_total (hu u),hq],hu u⟩

#print axioms realizar
#print axioms exacta
end Camaleonas
