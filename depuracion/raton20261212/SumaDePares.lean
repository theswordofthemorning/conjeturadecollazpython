/- Una suma de potencias de dos y tres con un sumando por cada entrada par. -/
import FrecuenciaRama

namespace SumaDePares
open Salidas TresUnos

def terminos : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, n =>
    let xs := (terminos j (T n)).map (fun x => 2*x)
    if n%2=0 then 3^peso j (T n) :: xs else xs

theorem doble (xs : List Nat) : (xs.map (fun x => 2*x)).sum=2*xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem cuantos (j n : Nat) : (terminos j n).length + peso j n = j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    have := ih (T n)
    simp only [terminos,peso]
    split <;> simp only [List.length_cons,List.length_map] <;> omega

theorem identidad (j n : Nat) :
    3^peso j n*(n+1)+(terminos j n).sum = 2^j*(iterar j n+1) := by
  induction j generalizing n with
  | zero => simp [peso,iterar,terminos]
  | succ j ih =>
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,← ih,Nat.mul_add 2]
    simp only [terminos,peso]
    split
    · rename_i h
      have he : 2*(T n+1)=n+1+1 := by unfold T; rw [if_pos h]; omega
      rw [List.sum_cons,doble,h,Nat.add_zero,Nat.mul_left_comm 2 (3^_),he,
        Nat.mul_add _ (n+1) 1,Nat.mul_one,Nat.add_assoc]
    · rename_i h
      have he : 2*(T n+1)=3*(n+1) := by unfold T; rw [if_neg h]; omega
      rw [doble,show n%2=1 by omega,Nat.pow_succ,Nat.mul_left_comm 2 (3^_),he,Nat.mul_assoc]

theorem forma {j n z : Nat} (hz : z ∈ terminos j n) :
    ∃ a b, a<j ∧ b≤j ∧ z=2^a*3^b := by
  induction j generalizing n z with
  | zero => simp [terminos] at hz
  | succ j ih =>
    have hn : z=3^peso j (T n) ∨ z ∈ (terminos j (T n)).map (fun x => 2*x) := by
      simp only [terminos] at hz
      split at hz
      · exact List.mem_cons.mp hz
      · exact Or.inr hz
    rcases hn with he|he
    · have := PruebaM.peso_le j (T n)
      exact ⟨0,peso j (T n),by omega,by omega,by simp [he]⟩
    obtain ⟨x,hx,hr⟩ := List.mem_map.mp he
    obtain ⟨a,b,ha,hb,hf⟩ := ih hx
    exact ⟨a+1,b,by omega,by omega,by rw [← hr,hf,Nat.pow_succ',Nat.mul_assoc]⟩

theorem cota {j n z : Nat} (hz : z ∈ terminos j n) :
    z ≤ 6^j ∧ ∃ a b, z=2^a*3^b := by
  obtain ⟨a,b,ha,hb,rfl⟩ := forma hz
  have he := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt ha))
    (Nat.pow_le_pow_right (by decide : 0<3) hb)
  rw [← Nat.mul_pow] at he
  exact ⟨he,a,b,rfl⟩

/-- Especialización aritmética externa de Evertse, teorema 2, lugar dos.
M es impar positivo y r positivo. El primer término es u*v. -/
def Estimacion (E M r : Nat) : Prop :=
  ∃ C, 0<C ∧ ∀ H b u v k : Nat, ∀ xs : List Nat, 0<u → 0<v → v ∣ (3*M)^k →
    u*v≤H → xs.length ≤ E → (∀ z ∈ xs, z≤H ∧ ∃ a c, z=2^a*3^c) →
    2^b ∣ u*v+xs.sum → 2^(r*b) ≤ C*H*u^r

theorem desde_estimacion {E M r : Nat} (hr : 3≤r) (h : Estimacion E M r) :
    ∃ C, 0<C ∧ ∀ j n u v k b : Nat, n<2^j → j≤peso j n+E →
    n+1=u*v → v ∣ M^k → 2^b ∣ iterar j n+1 →
    2^((r-3)*j+r*b) ≤ C*u^r := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  intro j n u v k b hn hp huv hv hb
  have hu : 0<u := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at huv
  have ht : 0<v := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at huv
  let q := peso j n
  have hq : q≤j := PruebaM.peso_le j n
  have hx : u*(3^q*v)=3^q*(n+1) := by rw [Nat.mul_left_comm,← huv]
  have hd : 3^q*v ∣ (3*M)^(q+k) := by
    rw [Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
      (Nat.dvd_trans hv (Nat.pow_dvd_pow _ (by omega)))
  have hy : u*(3^q*v) ≤ 6^j := by
    rw [hx,Nat.mul_comm,show 6=2*3 by decide,Nat.mul_pow]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hq)
  have hl : (terminos j n).length ≤ E := by have := cuantos j n; omega
  have hs : 2^(j+b) ∣ u*(3^q*v)+(terminos j n).sum := by
    rw [hx,identidad,Nat.pow_add]
    exact Nat.mul_dvd_mul_left _ hb
  have ha := he _ _ _ _ _ _ hu (Nat.mul_pos (Nat.pow_pos (by decide)) ht) hd hy hl
    (fun _ hh => cota hh) hs
  have hz := Nat.pow_le_pow_left (by decide : 6≤2^3) j
  have hm := Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hz))
  rw [← Nat.pow_mul,Nat.mul_comm C,Nat.mul_assoc,show r*(j+b)=3*j+((r-3)*j+r*b) by
    rw [Nat.mul_add, Nat.sub_mul]; have := Nat.mul_le_mul_right j hr; omega,Nat.pow_add] at hm
  exact Nat.le_of_mul_le_mul_left hm (Nat.two_pow_pos _)

#print axioms identidad
#print axioms cuantos
#print axioms forma
#print axioms desde_estimacion
end SumaDePares
