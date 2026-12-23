import CodexBIntercepcion

/- Codex B · La cota con k tritos se alcanza en una progresión
   infinita. Se puede elegir par el parámetro del levantamiento. -/
namespace CodexBOptimoModular
open Salidas Reinicios PrecioCamino PrecioInverso CodexBIntercepcion
variable {y v k d a : ℕ}

def Exacta (d k y v : ℕ) :=
  2^d*(y+3^k*v)=minimo d (y+3^k*v)+tope d k y

theorem propaga (p : Exacta d k y v) (j : ℕ) : Exacta d k y (v+3^d*j) := by
  unfold Exacta at *
  rw [show y+3^k*(v+3^d*j)=y+3^k*v+3^d*(3^k*j) by ring,
    CodexBReservaPrecio.traslada, mul_add _ (y+3^k*v),p]
  omega

theorem par (p : ∃ v, Exacta d k y v) : ∃ v, Exacta d k y (2*v) := by
  obtain ⟨v,g⟩ := p
  by_cases e : v%2=0
  · exact ⟨v/2,by rwa [show 2*(v/2)=v by omega]⟩
  have f : 3^d%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow];decide
  exact ⟨(v+3^d)/2,by rw [show 2*((v+3^d)/2)=v+3^d*1 by omega];exact propaga g 1⟩

theorem libre (d y : ℕ) : ∃ v, Exacta d 0 y v := by
  let n := 3^d*(y+1)
  have q := Nat.le_mul_of_pos_left (y+1) (show 0<3^d by positivity)
  have t : y<n := by unfold n;omega
  let v := n-1-y
  have e : y+3^0*v=n-1 := by unfold v;rw [pow_zero,one_mul];omega
  have f := CodexBMaximo.todos_impares d (y+1) (by omega)
  have g := menor d (2^d*(y+1)-1)
  rw [f.1,bruto,f.2] at g
  have z : tope d 0 y=3^d-2^d := by cases d <;> simp [tope]
  refine ⟨v,le_antisymm (cota d 0 y v) ?_⟩
  change 2^d * _ ≥ _ + _
  rw [e,z]
  have m : 3^d*(2^d*(y+1)-1)+3^d=2^d*n := by
    have p : 0<2^d*(y+1) := by positivity
    rw [←mul_add_one, Nat.sub_add_cancel (show 1≤2^d*(y+1) from p)]
    unfold n;ring
  have a := Nat.pow_le_pow_left (show (2:ℕ)≤3 by decide) d
  have b : 2^d*(n-1)+2^d=2^d*n := by rw [←mul_add_one,Nat.sub_add_cancel (by omega)]
  change minimo d (n-1)≤_ at g
  omega

theorem existe (d k y : ℕ) : ∃ v, Exacta d k y v := by
  induction d generalizing k y with
  | zero => exact ⟨0,by simp [Exacta,minimo,tope]⟩
  | succ d ih =>
    cases k with
    | zero => exact libre _ _
    | succ k =>
      have even (e : tope (d+1) (k+1) y=tope d (k+1) (2*y)) :
          ∃ v, Exacta (d+1) (k+1) y v := by
        obtain ⟨v,g⟩ := par (ih (k+1) (2*y))
        unfold Exacta at g
        have z : 2*y+3^(k+1)*(2*v)=2*(y+3^(k+1)*v) := by ring
        rw [z,←mul_assoc,←pow_succ] at g
        refine ⟨v,le_antisymm (cota _ _ _ _) ?_⟩
        rw [e,g,minimo]
        split <;> omega
      by_cases p : y%3=2
      · rcases le_total (2^d+3*tope d k ((2*y-1)/3)) (tope d (k+1) (2*y)) with u|u
        · exact even (by rw [tope,ite_eq_left p,max_eq_left u])
        obtain ⟨v,g⟩ := par (ih k ((2*y-1)/3))
        have h : (y+3^(k+1)*v)%3=2 := by rw [pow_succ',mul_assoc];omega
        have f : (2*(y+3^(k+1)*v)-1)/3=(2*y-1)/3+3^k*(2*v) := by
          rw [pow_succ',mul_assoc,mul_comm 2 v,←mul_assoc (3^k)];omega
        have j : 3*((2*(y+3^(k+1)*v)-1)/3)+1=2*(y+3^(k+1)*v) := by omega
        have q := congrArg (fun z=>2^d*z) j
        rw [mul_add _ _ 1,mul_one,mul_left_comm (2^d) 3,←mul_assoc (2^d) 2,←pow_succ] at q
        unfold Exacta at g
        rw [←f] at g
        refine ⟨v,le_antisymm (cota _ _ _ _) ?_⟩
        rw [tope,ite_eq_left p,max_eq_right u,minimo,ite_eq_left h]
        omega
      exact even (by rw [tope,ite_eq_right p])

theorem infinitas (d k y : ℕ) : ∃ v, ∀ j, Exacta d k y (v+3^d*j) := by
  obtain ⟨v,g⟩ := existe d k y
  exact ⟨v,propaga g⟩

end CodexBOptimoModular

#print axioms CodexBOptimoModular.libre
#print axioms CodexBOptimoModular.existe
#print axioms CodexBOptimoModular.infinitas
