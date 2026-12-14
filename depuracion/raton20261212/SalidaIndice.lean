/- La salida de los dos prefijos en el estado normalizado de Y. -/
import IndiceOscila
namespace SalidaIndice
open FijoP Fuego Salidas TresUnos SeparacionP SieteRelojes

def Elegido (c d : Nat) := c=3 ∧ d=5 ∨ c=5 ∧ d≤2
instance (c d : Nat) : Decidable (Elegido c d) := by unfold Elegido; infer_instance

def distancia (c : Nat) := if c=3 then 153 else 33
def pasos (c : Nat) := if c=3 then 256 else 64
def negativo (c d : Nat) := c*3^(grupo d)-1
def desfase (c k : Nat) := k+3-c

def Control (c d k b w : Nat) :=
  if Elegido c d then b=1 ∧ w+grupo d+distancia c=desfase c k
  else 3*(w+grupo d)+k+8≤3*desfase c k ∧
    (c=3 → d=1 → 11*(w+grupo d)+4*k≤11*desfase c k+31)

instance (c d k b w : Nat) : Decidable (Control c d k b w) := by
  unfold Control
  split <;> infer_instance

def Certificado (c d : Nat) :=
  let f := huella 460 (negativo c d)
  let p := huella 33 f.1
  p.1=f.1 ∧
  (if Elegido c d then p.2=33 else p.2≤22 ∧ (c=3 → d=1 → p.2≤21)) ∧
  ∀ i : Fin 33, let v := huella i.val f.1
    Control c d (460+i.val) v.1 (v.2+f.2)

instance (c d : Nat) : Decidable (Certificado c d) := by
  unfold Certificado
  dsimp only
  infer_instance
set_option maxRecDepth 24000 in
set_option maxHeartbeats 6400000 in
theorem tabla : ∀ j : Fin 7, Certificado 3 (j.val+1) ∧ Certificado 5 (j.val+1) := by
  decide +kernel
#print axioms tabla


theorem permanente {c d k : Nat} (hc : c=3 ∨ c=5) (hd : 1≤d) (hu : d≤7) (hk : 460≤k) :
    Control c d k (huella k (negativo c d)).1 (huella k (negativo c d)).2 := by
  have h := tabla ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at h
  have hf : Certificado c d := by
    rcases hc with rfl|rfl
    · exact h.1
    exact h.2
  obtain ⟨ha,hp,hi⟩ := hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [partir]
  dsimp only
  clear hk
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<33
    · exact hi ⟨n,hn⟩
    have hv := ih (n-33) (by omega)
    rw [show n=33+(n-33) by omega,partir 33,ha]
    dsimp only
    unfold Control desfase at hv ⊢
    by_cases he : Elegido c d
    · rw [if_pos he] at hv hp ⊢
      exact ⟨hv.1,by omega⟩
    rw [if_neg he] at hv hp ⊢
    refine ⟨by omega,?_⟩
    intro h3 h1
    have := hv.2 h3 h1
    have := hp.2 h3 h1
    omega

theorem peso_imitar {k h x n : Nat} (hx : x+h=2^k*n) : peso k x=(huella k h).2 := by
  induction k generalizing h x n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hx
    have he : T x+U h=2^k*(3^(h%2)*n) := by
      rw [Nat.mul_left_comm (2^k)]
      unfold T U
      rcases (show h%2=0 ∨ h%2=1 by omega) with hh|hh <;> rw [hh] <;> split <;> simp <;> omega
    rw [peso,huella,ih he,show x%2=h%2 by omega]

theorem estado {c d k z n : Nat} (hc : c=3 ∨ c=5) (hd : 1≤d) (hu : d≤7) (hk : 460≤k)
    (hz : z+c=2^k*n) :
    let A := 2+z
    let B := 1+3^(grupo d)*z
    iterar k A+1=3^(desfase c k)*n ∧ peso k A=desfase c k ∧
    (if Elegido c d then
      iterar k B+1=3^(desfase c k-distancia c)*n ∧ peso k B+grupo d+distancia c=desfase c k
    else 3*(peso k B+grupo d)+k+8≤3*desfase c k ∧
      (c=3 → d=1 → 11*(peso k B+grupo d)+4*k≤11*desfase c k+31)) := by
  dsimp only
  have h1 : iterar k (2+z)+1=3^(desfase c k)*n ∧ peso k (2+z)=desfase c k := by
    unfold desfase
    rcases hc with rfl|rfl
    · rw [show k+3-3=k by omega]
      exact menos_uno (by omega)
    rw [show k+3-5=k-2 by omega]
    exact menos_tres (by omega) (by omega)
  refine ⟨h1.1,h1.2,?_⟩
  have h2 : 1+3^(grupo d)*z+negativo c d=2^k*(3^(grupo d)*n) := by
    rw [Nat.mul_left_comm (2^k),←hz,Nat.mul_add,Nat.mul_comm (3^(grupo d)) c]
    unfold negativo
    have := Nat.mul_pos (by omega : 0<c) (Nat.pow_pos (n:=grupo d) (by decide : 0<3))
    omega
  rw [peso_imitar h2]
  have hv := permanente hc hd hu hk
  unfold Control at hv
  split
  next he =>
    rw [if_pos he] at hv
    have ha := imitar _ _ _ _ h2
    rw [hv.1,←Nat.mul_assoc,←Nat.pow_add] at ha
    exact ⟨by rw [ha,←hv.2,Nat.add_sub_cancel],hv.2⟩
  next he =>
    rw [if_neg he] at hv
    exact hv

#print axioms permanente
#print axioms estado
end SalidaIndice
