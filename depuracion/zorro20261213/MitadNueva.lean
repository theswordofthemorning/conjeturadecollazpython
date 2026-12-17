/- Un impar y potencias de dos sitúan una visita en la última mitad.
   P y D bastan para que transmita todas las hojas desde el plazo cero. -/
import FranjaCono
namespace MitadNueva
open Salidas Copa RaicesGrafo TerminalesHuella RedHuellas IndiceOnce.Conos
open TrasladoCono FranjaCono
set_option maxHeartbeats 1200000
variable {a s n d j t L H y : Nat}

theorem escalar (p : 0<a) (u : a≤n) :
    ∃ k, n<2^k*a ∧ 2^k*a≤2*n := by
  suffices z : ∀ w b, n-b=w → 0<b → b≤n → ∃ k, n<2^k*b ∧ 2^k*b≤2*n from
    z _ _ rfl p u
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro b r g h
    by_cases f : 2*b≤n
    · obtain ⟨k,i,l⟩ := ih (n-2*b) (by omega) _ rfl (by omega) f
      exact ⟨k+1,by rw [Nat.pow_succ,Nat.mul_assoc]; exact ⟨i,l⟩⟩
    exact ⟨1,by omega⟩

theorem unidad (p : a%3=2) (i : Nat) : (2^i*a)%3≠0 := by
  induction i with
  | zero => simp [p]
  | succ i ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

theorem residuo (h : n%3≠0) : ∃ j : Fin 18, (2^j.val+6)%27=n%27 := by
  have f : ∀ r : Fin 27, r.val%3≠0 → ∃ i : Fin 18, (2^i.val+6)%27=r.val := by
    decide +kernel
  exact f ⟨n%27,by omega⟩ (by simp; omega)

theorem pares (h : Hoja a s) (i : Nat) : Hoja (2^i*a) s := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact RedSinPlazo.doble ih

theorem bajar {x b : Nat} (h : 3*x+2^j=2^j*(4*b)) (p : 2≤b) :
    ∃ v, x=2^j*v ∧ 1<v ∧ v%4=1 ∧ 4*b=3*v+1 := by
  have c : 3*x=2^j*(4*b-1) := by rw [Nat.mul_sub_left_distrib]; omega
  have m : (4*b-1)%3=0 := by
    apply Classical.byContradiction
    intro f
    have w : ∀ k, (2^k*(4*b-1))%3≠0 := by
      intro k
      induction k with
      | zero => simpa using f
      | succ i ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega
    have := w j
    omega
  let v := (4*b-1)/3
  have g : 4*b-1=3*v := by unfold v; omega
  rw [g,Nat.mul_left_comm] at c
  exact ⟨v,by omega⟩

theorem visita {x : Nat} (p : 2≤a) (r : j+2≤t) (h : 3*x+2^j=2^t*a) :
    Visita x a ∧ ∀ s, Hoja a s → Hoja x s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at h
  obtain ⟨v,rfl,g,m,b⟩ := bajar (b:=2^k*a) h
    (Nat.le_trans p (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  constructor
  · refine ⟨j+(1+(1+k)),?_⟩
    rw [sumar,dobles,sumar,sumar]
    have t1 : iterar 1 v=2*(2^k*a) := paso _ (by omega)
    have t2 : iterar 1 (2*(2^k*a))=2^k*a := paso _ (by omega)
    rw [t1,t2,dobles]
  intro s e
  exact pares (FechasTerminales.paso (Or.inr (Or.inl ⟨g,m,b⟩)) (pares e k)) j

theorem colocar (h : a%3=2) (u : a≤27*d) :
    ∃ l, 262144*d≤l ∧ l<524288*d ∧ Visita (9*l+2) a ∧
       ∀ s, Hoja a s → Hoja (9*l+2) s := by
  obtain ⟨k,v,w⟩ := escalar (by omega) u
  have f : 262144*(27*d+1)≤2^(18+k)*a ∧ 2^(18+k)*a≤262144*(54*d) := by
    rw [Nat.pow_add,Nat.mul_assoc]
    omega
  have kp : 0<k := by
    cases k with
    | zero => omega
    | succ k => omega
  obtain ⟨j,m⟩ := residuo (unidad h (18+k))
  have r : 2^j.val≤2^17 := Nat.pow_le_pow_right (by decide) (by omega)
  let l := (2^(18+k)*a-(2^j.val+6))/27
  have e : 3*(9*l+2)+2^j.val=2^(18+k)*a := by unfold l; omega
  have low : 262144*d≤l := by omega
  have jp : 0<2^j.val := Nat.pow_pos (by decide)
  have high : l<524288*d := by omega
  exact ⟨l,low,high,visita (by omega) (by omega) e⟩

def Nueva (L H y l : Nat) := L≤2*l ∧ Red L H y (9*l+2)
noncomputable def masa (L H y : Nat) := contar (Nueva L H y) L

theorem extremo (h : Raiz a) (z : a≤27*d) (e : Enlace (524288*d) H y a) :
    0<contar (fun i => Nueva (524288*d) H y i ∧ Visita (9*i+2) a) (524288*d) := by
  obtain ⟨l,p,u,r,b⟩ := colocar h.2.1 z
  apply FranjaCono.positivo _ u
  refine ⟨⟨by omega,.vuelta (e _ ?_)⟩,r⟩
  intro s q
  exact .hoja (l:=l) u (.inl rfl) ⟨0,Nat.zero_le _,b s q⟩

end MitadNueva
#print axioms MitadNueva.colocar
#print axioms MitadNueva.extremo
