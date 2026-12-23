import CodexBFilaDoble

/- Codex B · En cada resto se puede repetir la franja de una clase m
   de forma compatible con la V de su centro. El conjunto tiene coste
   armónico infinito y por eso admite exclusiones sumables. -/
namespace CodexBMismoResto
open CodexBInterior CodexBFranjaPadres CodexBBalanceDoble CodexBClaseComun
open IgualdadIdentitaria CodexBVRepetidas
variable {n t R m y r M x : ℕ} {σ : Prop}

def Coherente (m R M r : ℕ) (σ : Prop) (n : ℕ) :=
  n%M=r ∧ Franja (Grupo m σ) R n ∧ Grupo m σ (2*n+1)

theorem reduce (g : Grupo m σ (2*x)) : Grupo m σ x := by
  unfold Grupo at *
  rwa [duplica] at g

theorem cabe (v : r<M) (l : R<t)
    (a : x≤2*(M*t+r+R)+1) (b : 2*(M*t+r)≤x+2*R) :
    ∃ z, z≤t+R ∧ t≤z+R ∧ ∃ u<2*M, x=u+2*M*z := by
  have k : 0<M := by omega
  have c : R≤M*R := Nat.le_mul_of_pos_left _ k
  have p : 0<2*M := by omega
  refine ⟨x/(2*M),?_ ,?_,x%(2*M),Nat.mod_lt _ p,(Nat.mod_add_div x (2*M)).symm⟩
  · rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p]
    rw [Nat.succ_eq_add_one]
    nlinarith only [a,v,c]
  · have d : t-R≤x/(2*M) := by
      rw [Nat.le_div_iff_mul_le p]
      rw [Nat.sub_mul]
      have : t*(2*M)≤x+R*(2*M) := by nlinarith only [b,c,Nat.zero_le r]
      omega
    omega

theorem extiende (v : r<M)
    (h : Franja (Fila (2*M) (fun i=>i<2*M) (Grupo m σ)) R t) :
    Coherente m R M r σ (M*t+r) := by
  have k : 0<M := by omega
  have u : t≤M*t := Nat.le_mul_of_pos_left _ k
  have f (x : ℕ) (a : x≤2*(M*t+r+R)+1) (b : 2*(M*t+r)≤x+2*R) :
      Grupo m σ x := by
    obtain ⟨z,l,q,s,o,e⟩ := cabe v h.1 a b
    rw [e]
    exact h.2 z l q s o
  refine ⟨by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt v],⟨h.1.trans_le (by omega),?_⟩,
    f _ (by omega) (by omega)⟩
  intro z l q
  exact reduce (f _ (by omega) (by omega))

theorem mismo (a : 0<m) (b : 0<y) (h : ¬Identicos m y) (v : r<M) (R : ℕ) (σ : Prop) :
    ¬Raro (Coherente m R M r σ) := by
  intro l
  have k : 0<2*M := by omega
  apply seleccion (S:=fun i=>i<2*M) a b h k ⟨0,k⟩ (fun _ g=>g) R σ
  apply (l.restringe (by omega : 0<M) r).menor
  exact fun _ q=>extiende v q.1

theorem impar (n m : ℕ) : Clase m (2*n+1) ↔ Clase m (V n) := by
  apply respeta
  refine ⟨1,0,?_⟩
  change paso (2*n+1)=V n
  rw [paso_impar (by omega)]
  unfold V;omega

end CodexBMismoResto
#print axioms CodexBMismoResto.cabe
#print axioms CodexBMismoResto.extiende
#print axioms CodexBMismoResto.mismo
