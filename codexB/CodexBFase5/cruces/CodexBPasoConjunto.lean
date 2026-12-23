import CodexBCarriles

/- Codex B · Operaciones paralelas de paridad, selección y paso. -/
namespace CodexBCarriles
open Salidas Reinicios
set_option exponentiation.threshold 2048
set_option maxRecDepth 7000
variable {n d x : ℕ} {f : ℕ → ℕ}

def canales (n : ℕ) := junta n (fun _=>1)

def lote (u : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,x,w => (x,w)
  | d+1,x,w =>
    let p := x &&& u
    lote u d ((x-p)/2+(x &&& ((p <<< 1024)-p))+p) (w+p)

theorem paridades (p : Cabe n f) :
    (junta n f &&& canales n)=junta n (fun i=>f i%2) := by
  unfold canales
  rw [inter p (fun _ _=>base)]
  simp only [Nat.and_one_is_mod]

theorem mitad (f : ℕ → ℕ) (n : ℕ) :
    (junta n f-junta n (fun i=>f i%2))/2=junta n (fun i=>f i/2) := by
  have e : junta n (fun i=>f i%2)+2*junta n (fun i=>f i/2)=junta n f := by
    rw [producto,suma]
    exact congr_junta (fun _ _=>Nat.mod_add_div _ _)
  rw [←e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

theorem filtro (p : Cabe n f) :
    let b := junta n (fun i=>f i%2)
    (junta n f &&& ((b <<< 1024)-b))=junta n (fun i=>if f i%2=0 then 0 else f i) := by
  let b := junta n (fun i=>f i%2)
  have h : (b <<< 1024)-b=(R-1)*b := by
    rw [Nat.shiftLeft_eq,Nat.sub_mul,one_mul,Nat.mul_comm b]
    rfl
  have hc : Cabe n (fun i=>(R-1)*(f i%2)) := by
    intro i _
    rcases Nat.mod_two_eq_zero_or_one (f i) with u|u <;>
      simp only [u,mul_zero,mul_one] <;> have := base <;> omega
  change (junta n f &&& ((b <<< 1024)-b))=_
  rw [h,show b=junta n (fun i=>f i%2) from rfl,producto,inter p hc]
  apply congr_junta
  intro i hi
  rcases Nat.mod_two_eq_zero_or_one (f i) with u|u
  · rw [u,mul_zero,Nat.and_zero,ite_eq_left rfl]
  rw [u,mul_one,ite_eq_right (by decide)]
  exact (Nat.and_two_pow_sub_one_eq_mod (f i) 1024).trans (Nat.mod_eq_of_lt (p i hi))

theorem paso_lote (p : Cabe n f) :
    let b := junta n (fun i=>f i%2)
    (junta n f-b)/2+(junta n f &&& ((b <<< 1024)-b))+b=junta n (fun i=>T (f i)) := by
  dsimp only
  rw [mitad,filtro p,suma,suma]
  apply congr_junta
  intro i _
  rw [T]
  split <;> omega

theorem acotado (x : ℕ) : T x≤2*x := by rw [T];split <;> omega

theorem corre (h : ∀ i<n, 2^d*f i<R) (w : ℕ) :
    lote (canales n) d (junta n f) w =
    (junta n (fun i=>iterar d (f i)), w+junta n (fun i=>peso d (f i))) := by
  induction d generalizing f w with
  | zero => simp only [lote,iterar,peso,nulo,add_zero]
  | succ d ih =>
    have r : Cabe n f := fun i b=>lt_of_le_of_lt
      (Nat.le_mul_of_pos_left (f i) (by positivity : 0<2^(d+1))) (h i b)
    have s : ∀ i<n, 2^d*T (f i)<R := by
      intro i hi
      apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (acotado _))
      rw [←mul_assoc,←pow_succ]
      exact h _ hi
    rw [lote]
    simp only [paridades r,paso_lote r,ih s,iterar,peso,add_assoc,suma]

end CodexBCarriles
#print axioms CodexBCarriles.corre
