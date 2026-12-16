/- Transporte de diferencias en una sola banda y control del redondeo. -/
import BandaOnce
namespace IndiceOnce.Cambios
open Banda Copa
set_option maxHeartbeats 1800000

def D (a : Nat) := Une a (a+1)
def W (Y a : Nat) := 36*Y≤a ∧ a≤144*Y
def Unidad (Y a : Nat) := 36*Y≤a ∧ a≤192*Y ∧ a%3≠0

-- Las cinco posibles salidas a una diferencia en una unidad.
def Cerca (a z : Nat) :=
  z=a ∨ 3*z=4*a ∨ 3*z=2*a+3 ∨ z=a+1 ∨ z=a+2
def Final (Y a : Nat) :=
  (∃ b, 3*b=2*a ∧ 4*Y≤b ∧ b≤1536*Y ∧ ¬Pregunta b) ∨
  (∃ z, Cerca a z ∧ Unidad Y z ∧ ¬D z)

theorem arriba {u : Nat} (p : 0<u) (a : Pregunta (2*u)) (b : D (4*u)) :
    D (3*u) := by
  unfold Pregunta at a
  rw [show 2*(2*u)=4*u by omega] at a
  exact (doble_triple _ p).inv.encadena (a.encadena (b.encadena (sube _)))

theorem abajo {u : Nat} (p : 0<u) (a : D (2*u)) (b : D (2*u+1))
    (c : D (3*u+1)) (d : D (3*u+2)) : D (3*u) := by
  have e : Une (2*u+2) (3*u+3) := by
    rw [show 2*u+2=2*(u+1) by omega,show 3*u+3=3*(u+1) by omega]
    exact doble_triple _ (by omega)
  exact (doble_triple _ p).inv.encadena
    (a.encadena (b.encadena (e.encadena (c.encadena d).inv)))

theorem avanza {Y a : Nat} (hy : 0<Y) (u : W Y a) (h : ¬D a) (l : ¬Final Y a) :
    ∃ b, W Y b ∧ ¬D b ∧ (3*b=2*a ∨ 3*b=4*a) := by
  unfold W at u
  have z (q : Nat) (c : Cerca a q) (e : Unidad Y q) : D q :=
    Classical.byContradiction (fun m => l (Or.inr ⟨q,c,e,m⟩))
  have p : a%3=0 := by
    apply Classical.byContradiction
    intro t
    exact h (z _ (Or.inl rfl) (by unfold Unidad; omega))
  let i := a/3
  have g : a=3*i := by unfold i; omega
  have o : 0<i := by omega
  rw [g] at h
  by_cases s : a≤108*Y ∨ i%3≠0
  · have e : Pregunta (2*i) :=
      Classical.byContradiction (fun m => l (Or.inl ⟨2*i,by omega,by omega,by omega,m⟩))
    have v : ¬D (4*i) := fun d => h (arriba o e d)
    have k : a≤108*Y := by
      apply Classical.byContradiction
      intro r
      exact v (z _ (by unfold Cerca; omega) (by unfold Unidad; omega))
    exact ⟨4*i,by unfold W; omega,v,Or.inr (by omega)⟩
  have b := z (2*i+1) (by unfold Cerca; omega) (by unfold Unidad; omega)
  have c := z (3*i+1) (by unfold Cerca; omega) (by unfold Unidad; omega)
  have d := z (3*i+2) (by unfold Cerca; omega) (by unfold Unidad; omega)
  exact ⟨2*i,by unfold W; omega,fun e => h (abajo o e b c d),Or.inl (by omega)⟩

theorem carga {Y : Nat} (hy : 0<Y) (a : Nat) (e : W Y a) (h : ¬D a) :
    ∃ b i j, Final Y b ∧ W Y b ∧ 3^i*b=2^j*a ∧ 3^i≤144*Y := by
  obtain ⟨t,k,hk,hk3⟩ := quitar_tres a (by unfold W at e; omega)
  have pk : 0<k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0,Nat.mul_zero] at hk
    unfold W at e
    omega
  have aux : ∃ b i j, Final Y b ∧ W Y b ∧ 3^i*b=2^j*a ∧ i≤t := by
    clear pk
    induction t generalizing a k with
    | zero =>
      have f : Final Y a :=
        Or.inr ⟨a,Or.inl rfl,by simp at hk; unfold W at e; unfold Unidad; omega,h⟩
      exact ⟨a,0,0,f,e,rfl,Nat.le_refl _⟩
    | succ t ih =>
      by_cases z : Final Y a
      · exact ⟨a,0,0,z,e,rfl,by omega⟩
      obtain ⟨c,w,l,s⟩ := avanza hy e h z
      obtain ⟨d,r,hd⟩ : ∃ d, 3*c=2^d*a ∧ (2^d*k)%3≠0 := by
        rcases s with s|s
        · exact ⟨1,s,by omega⟩
        · exact ⟨2,s,by omega⟩
      have f : c=3^t*(2^d*k) := by
        rw [hk,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^d) 3,
            Nat.mul_left_comm (2^d) (3^t)] at r
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) r
      obtain ⟨b,i,j,p,q,r1,t1⟩ := ih c w l _ f hd
      refine ⟨b,i+1,j+d,p,q,?_,by omega⟩
      rw [Nat.pow_succ',Nat.mul_assoc,r1,Nat.mul_left_comm 3,r,←Nat.mul_assoc (2^j),
          ←Nat.pow_add]
  obtain ⟨b,i,j,p,q,r,t1⟩ := aux
  refine ⟨b,i,j,p,q,r,?_⟩
  have g := Nat.le_mul_of_pos_right (3^t) pk
  rw [←hk] at g
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) t1) (Nat.le_trans g e.2)

theorem giro {a b c : Nat} (pc : 0<c) (e : 2*c≤a ∧ a≤2*c+1)
    (s : (3*c≤b ∧ b≤3*c+2) ∨ (3*c-1≤2*b ∧ 2*b≤3*c+2))
    (h : D (2*c)) (p : D (3*c-1)) (q : D (3*c)) (r : D (3*c+1))
    (u : Pregunta b) : Une a b := by
  have i : Une a (2*c) := by
    rcases (show a=2*c ∨ a=2*c+1 by omega) with f|f
    · rw [f]; exact identidad _
    · rw [f]; exact h.inv
  have j (z : Nat) (v : 3*c-1≤z ∧ z≤3*c+2) : Une a z := by
    apply (i.encadena (doble_triple _ pc)).encadena
    rcases (show z=3*c-1 ∨ z=3*c ∨ z=3*c+1 ∨ z=3*c+2 by omega) with f|f|f|f
    · unfold D at p
      rw [show 3*c-1+1=3*c by omega] at p
      rw [f]; exact p.inv
    · rw [f]; exact identidad _
    · rw [f]; exact q
    · rw [f]; exact q.encadena r
  rcases s with s|s
  · exact j b (by omega)
  · exact (j (2*b) s).encadena u.inv

#print axioms avanza
#print axioms carga
#print axioms giro
end IndiceOnce.Cambios
