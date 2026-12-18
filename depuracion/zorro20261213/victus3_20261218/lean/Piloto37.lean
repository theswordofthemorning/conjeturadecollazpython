import Anclas

namespace Piloto37
open Salidas Reinicios IdentidadBase
set_option maxHeartbeats 2000000

def inicio (v : Nat) := 36781471 + 1236950581248*v
def menor (v : Nat) := 33592851 + 1129718145924*v
def centro (v : Nat) := 151167832 + 5083731656658*v
def izq (v : Nat) := 50389277 + 1694577218886*v

theorem padre (v : Nat) : inicio v=n (62+2^21*v) := by
  unfold inicio n
  omega

theorem tramo (v : Nat) :
    peso 36 (inicio v)=24 ∧ iterar 36 (inicio v)=centro v := by
  have e : inicio v = 36781471+2^36*(18*v) := by unfold inicio; omega
  have p : peso 36 36781471 = 24 := by decide +kernel
  have c : iterar 36 36781471 = 151167832 := by decide +kernel
  rw [e,(alzar 36 _ _).1,(alzar 36 _ _).2,p,c]
  unfold centro
  exact ⟨rfl,by omega⟩

theorem orden (v : Nat) :
    0<menor v ∧ menor v<inicio v ∧ inicio v<2*menor v ∧
    inicio v<izq v ∧ inicio v<centro v/2 ∧ menor v%3=0 ∧ centro v%2=0 := by
  unfold menor inicio izq centro
  omega

theorem pasos (v : Nat) :
    izq v=(centro v-1)/3 ∧ T (menor v)=izq v ∧
    T (izq v)=centro v/2 ∧ T (centro v)=centro v/2 := by
  unfold T menor centro izq
  repeat' first | split | constructor
  all_goals omega

theorem identidad (v : Nat) :
    0<menor v ∧ menor v<inicio v ∧
    iterar 37 (inicio v)=iterar 2 (menor v) := by
  have c := (tramo v).2
  obtain ⟨_,a,b,d⟩ := pasos v
  have h := orden v
  refine ⟨h.1,h.2.1,?_⟩
  rw [show 37=36+1 by rfl,Anclas.ultimo,c,d]
  simp [iterar,a,b]

def Sin (v sitio : Nat) :=
  ∀ w, 0<w → w<inicio v → ∀ j, iterar j w≠sitio

theorem unico_izq (v : Nat) (s : Sin v (2*izq v))
    (w : Nat) (hw : 0<w) (h : w<inicio v) (j : Nat)
    (p : iterar j w=izq v) : w=menor v := by
  have q := orden v
  have eq : 3*menor v+1=2*izq v := by unfold menor izq; omega
  cases j with
  | zero => rw [iterar] at p; omega
  | succ j =>
    have z := s w hw h j
    rw [Anclas.ultimo] at p
    have r : iterar j w=menor v := by unfold T at p; split at p <;> omega
    have a : ∀ l x, iterar l x=menor v → x=menor v ∨ 2*menor v≤x := by
      intro l
      induction l with
      | zero => intro x hx; exact .inl hx
      | succ l ih =>
        intro x hx
        have b : ∀ k y, iterar k y=menor v → y%3=0 := by
          intro k y he
          induction k generalizing y with
          | zero => rw [iterar] at he; omega
          | succ k ik =>
            rw [iterar] at he
            have u := ik _ he
            unfold T at u
            split at u <;> omega
        rw [iterar] at hx
        have i := ih _ hx
        have j := b _ _ hx
        unfold T at i j
        split at j <;> split at i <;> omega
    have := a j w r
    omega

theorem primera (v : Nat) (c : Sin v (centro v)) (e : Sin v (2*izq v)) :
    (∀ i, i≤36 → ∀ w, 0<w → w<inicio v → ∀ j, iterar j w≠iterar i (inicio v)) ∧
    (0<menor v ∧ menor v<inicio v ∧ iterar 2 (menor v)=iterar 37 (inicio v)) ∧
    (∀ w, 0<w → w<inicio v → ∀ j, iterar j w=iterar 37 (inicio v) → w=menor v) := by
  obtain ⟨a,b,_,_,d,_,p⟩ := orden v
  apply Anclas.unica (h:=1) (tramo v).2 p d ⟨a,b⟩ _ c
  · rw [←(pasos v).1]
    exact unico_izq v e
  · change iterar 2 (menor v)=_
    rw [←(identidad v).2.2,show 37=36+1 by rfl,Anclas.ultimo,(tramo v).2]

#print axioms padre
#print axioms tramo
#print axioms orden
#print axioms pasos
#print axioms identidad
#print axioms unico_izq
#print axioms primera
end Piloto37
